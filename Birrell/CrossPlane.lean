module

public import Birrell.CrossValue
public import Birrell.CrossDomain

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {B V U e : ℝ} {ν : Budget}

def limit (ν : Budget) (e : ℝ) := match ν with
  | .mean => 4*e
  | .cap => 3*e

def link (ν : Budget) (e B V : ℝ) := match ν with
  | .mean => meanLink B (4*e-V)
  | .cap => capLink B (3*e-V) e

def region (ν : Budget) (e B V : ℝ) :=
  0.33 ≤ B ∧ B ≤ 2.4 ∧ 0 ≤ V ∧ V ≤ limit ν e

def planeValue (ν : Budget) (e B V : ℝ) := value B V (link ν e B V)

theorem region_bound (he : e ≤ critical) (s : region ν e B V) : V ≤ 0.268 := by
  have l := s.2.2.2
  cases ν <;> simp only [limit] at l <;> linarith [critical_cutoffs.2]

theorem link_positive (lo : 0 ≤ e) (hi : e ≤ critical) (s : region ν e B V) :
    0 < link ν e B V := by
  obtain ⟨bl,_,v0,vm⟩ := s
  have ce := critical_cutoffs.2
  cases ν <;> simp only [link,limit] at *
  · exact Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  · unfold capLink
    apply sub_pos.mpr
    apply Real.sqrt_lt_sqrt (by exact mul_nonneg (sub_nonneg.mpr vm) lo)
    nlinarith [mul_nonneg (sub_nonneg.mpr bl) (show 0 ≤ 1-e by linarith)]

theorem plane_choice (lo : 0 ≤ e) (hi : e ≤ critical) (s : region ν e B V) :
    ∃ c : Choice ν e, fullGram c.z.1 = gram3 (point B V (link ν e B V)) ∧
      c.value (1/5) = planeValue ν e B V := by
  have vm := region_bound hi s
  obtain ⟨bl,br,hv,v⟩ := s
  have small := critical_cutoffs.2
  have A : 0 < 3-B-V := by linarith
  have b0 : 0 < B := by linarith
  have va : V ≤ 3-B-V := by linarith
  have vb : V ≤ B := by linarith
  cases ν <;> simp only [limit] at v
  · obtain ⟨c,g,w,_⟩ := prepare_mean A b0 hv va vb v (by linarith) (by linarith)
    exact ⟨c,g,w⟩
  · obtain ⟨c,g,w,_⟩ := prepare_cap A b0 hv va vb lo (by linarith) v (by linarith)
    exact ⟨c,g,w⟩

theorem plane_seed (lo : 0 ≤ e) (hi : e ≤ critical) (s : region ν e B V) :
    ∃ p l, seed ν e e p l ∧ p-l/5=planeValue ν e B V := by
  obtain ⟨c,g,w⟩ := plane_choice lo hi s
  have va : V ≤ 3-B-V := by linarith [region_bound hi s,s.2.1]
  refine ⟨pureScore c.z.1 c.z.2.1,loss c.z,
    ⟨4,c.z.1,J,c.z.2.1,c.z.2.2,B,V,link ν e B V,c.ok.1,J_proj,J_rank,c.ok.2.1,
    c.ok.2.2,c.omitted,g,by linarith [s.1],s.2.2.1,va,(link_positive lo hi s).le,
    c.cap,c.cost.symm,rfl,rfl⟩,?_⟩
  rw [← w,Choice.value]; ring

theorem reference_region (ν : Budget) (lo : 0 ≤ e) : region ν e 1 (2*e) := by
  cases ν <;> norm_num [region,limit] <;> constructor <;> linarith

theorem reference_link (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ critical) :
    link ν e 1 (2*e) = 1-2*e := by
  have eh := hi.trans critical_range.2.le
  cases ν
  · rw [link,meanLink,show 4*e-2*e=2*e by ring,← sq,Real.sqrt_sq (by linarith)]
  · rw [link,capLink,show 3*e-2*e=e by ring,← sq,← sq,Real.sqrt_sq (by linarith),Real.sqrt_sq lo]
    ring

theorem reference_value (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ critical) :
    planeValue ν e 1 (2*e) = R e - L3 e/5 := by
  obtain ⟨c,g,_⟩ := plane_choice lo hi (reference_region ν lo)
  rw [reference_link ν lo hi] at g
  have he := hi.trans critical_range.2.le
  have u : (1-2*e)^2 ≤ 1 := by nlinarith
  obtain ⟨_,eq,w⟩ := evaluation g (by norm_num) (by norm_num) (by linarith) (by linarith) u
  obtain ⟨ec,ek,ea⟩ := coefficients 1 (2*e) (1-2*e)
  have k : coeffK 1 (2*e) ((1-2*e)^2/3)=0 := by unfold coeffK;ring
  have a : 4*coeffA 1 (2*e) ((1-2*e)^2/3) = (8*e*(1-e))^2 := by unfold coeffA;ring
  rw [ec,ea,ek,k,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,a,
    Real.sqrt_sq (by nlinarith)] at eq
  have t : (biasP (point 1 (2*e) (1-2*e)))^2 = (2*C e)^2 := by
    rw [eq,mul_pow,C_sq lo he,coeffC,S];ring
  rw [planeValue,reference_link ν lo hi,w,t,Real.sqrt_sq (by have := C_pos lo he; positivity),
    show 3-1-2*e=2*(1-e) by ring,abs_of_nonneg (sub_nonneg.mpr
      (Real.sqrt_le_sqrt (by linarith : (1:ℝ) ≤ 2*(1-e)))),Real.sqrt_one,R,L3]
  ring

end
end Birrell.Decode.Cross
