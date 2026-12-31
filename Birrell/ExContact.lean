module

public import Birrell.ExCert
public import Birrell.ExThreshold

/-! Contact Gram matrices in coordinates with the fourth column real and positive. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def fullGram (A : M 4 4) : M 4 4 := (4:ℂ) • (Aᴴ * A)

def contactGram : M 4 4 := 1 + (1/2:ℂ) •
  !![0, Complex.I, -Complex.I, 1;
    -Complex.I, 0, Complex.I, 1;
    Complex.I, -Complex.I, 0, 1;
    1, 1, 1, 0]

theorem contact_spectrum {z : Data} (hz : z ∈ feasible) (hd : defect critical z = 0) :
    (∃ V : unitary (M 4 4), z.1ᴴ*z.1 = spectralMat V (spec critical 0 0)) ∧
    ∀ i l, i ≠ l → overlap z.1 i l = (1-2*critical)^2/3 := by
  obtain ⟨lo,hi⟩ := critical_range
  rcases z with ⟨A,O,D⟩
  change WeightedFour A ∧ (∀ j, BinaryObservable (O j)) ∧ NullExclusion D at hz
  rcases hz with ⟨ha,hO,_⟩
  change slack critical (projectorCost J (A*Aᴴ)) (pureScore A O) = 0 at hd
  rw [pureScore,as_margin lo.le hi.le] at hd
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  obtain ⟨T,ht,f,_⟩ := transport ho.nn he
  have hc := (plane_bound ho ht J_proj J_rank.le f).1
  have hx : WeightedFour (frame V (spec q a b)) := by
    rw [diag_weighted,frame_gram V ho.nn,← he]
    exact diag_weighted.mp ha
  have hh := tangent lo.le hi.le hx ho (frame_gram V ho.nn) hc (fun _ => C critical)
    (response (pureLetters A) O) (fun j => by rw [← f];exact cmp_bound (hO j) ht _ j)
  obtain ⟨rfl,_,rfl,rfl,r⟩ := hh.2 hi hd
  refine ⟨⟨V,he⟩,?_⟩
  intro i l il
  simpa only [overlap,frame_gram V ho.nn,he] using r rfl i l il

theorem contact_identities {z : Data} (hz : z ∈ feasible) (hd : defect critical z = 0) :
    (fullGram z.1 - 1)^2 = (3/4:ℂ) • (1:M 4 4) ∧
    ∀ i l, i ≠ l → Complex.normSq (fullGram z.1 i l) = 1/4 := by
  obtain ⟨⟨V,hV⟩,hp⟩ := contact_spectrum hz hd
  have ds : (1-2*critical)^2 = 3/4 := by
    unfold critical
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  constructor
  · let s := spec critical 0 0
    let t (i : Fin 4) := 4*s i-1
    have vv : (V : M 4 4)*(V : M 4 4)ᴴ = 1 := V.property.2
    have lin : fullGram z.1 - 1 = spectralMat V t := by
      have a : Matrix.diagonal (fun i => (t i : ℂ)) =
          (4 : ℂ) • Matrix.diagonal (fun i => (s i : ℂ)) - 1 := by
        ext i j : 2
        by_cases h : i = j
        · subst j; simp [t]
        · simp [h]
      rw [fullGram,hV,spectralMat,spectralMat,a,Matrix.mul_sub,Matrix.mul_smul,
        Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,vv]
    have mul : (fun i => t i * t i) = (fun _ => 3/4) := by
      funext i
      fin_cases i <;> simp [t,s,spec] <;> linarith
    rw [lin,pow_two,spectral_mul,mul,spectralMat]
    have c : Matrix.diagonal (fun _ : Fin 4 => ((3/4:ℝ) : ℂ)) = (3/4:ℂ) • (1:M 4 4) := by
      ext i j : 2
      by_cases h : i = j
      · subst j; simp
      · simp [h]
    rw [c,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,vv]
  · intro i l il
    have h := hp i l il
    rw [ds,overlap] at h
    rw [fullGram,Matrix.smul_apply,smul_eq_mul,map_mul]
    norm_num
    linarith

private theorem cyclic_phase (a b c : ℂ)
    (ha : a + star c = 0) (hb : b + star a = 0) (hc : c + star b = 0)
    (hn : Complex.normSq a = 1/4) :
    b = a ∧ c = a ∧ (a = Complex.I/2 ∨ a = -Complex.I/2) := by
  have ca : c = a := by
    rw [eq_neg_of_add_eq_zero_left hc,eq_neg_of_add_eq_zero_left hb,star_neg,star_star,neg_neg]
  rw [ca] at ha
  have ba := (add_right_cancel (hb.trans ha.symm) : b = a)
  refine ⟨ba,ca,?_⟩
  have re : a.re = 0 := by
    have z := congrArg Complex.re ha
    simp at z
    linarith
  rw [Complex.normSq_apply,re] at hn
  have im : a.im^2 = (1/2:ℝ)^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp im with h|h
  · left; apply Complex.ext <;> simp [re,h]
  · right; apply Complex.ext <;> simp [re,h,div_eq_mul_inv]

theorem contact_classify {H : M 4 4} (hh : H.IsHermitian) (hn : ∀ i, H i i = 1)
    (hs : (H-1)^2 = (3/4:ℂ) • (1:M 4 4))
    (ho : ∀ i l, i ≠ l → Complex.normSq (H i l) = 1/4)
    (hg : ∀ i : Fin 4, i ≠ 3 → 0 < H i 3) :
    H = contactGram ∨ H = contactGram.map star := by
  have col (i : Fin 4) (hi : i ≠ 3) : H i 3 = 1/2 := by
    obtain ⟨h,r⟩ := Complex.nonneg_iff.mp (hg i hi).le
    have d := ho i 3 hi
    rw [Complex.normSq_apply,← r] at d
    apply Complex.ext <;> simp [← r]
    nlinarith
  have sym (i j) : H j i = star (H i j) := by
    simpa using congrArg (fun A : M 4 4 => A j i) hh.eq.symm
  have c0 := col 0 (by decide)
  have c1 := col 1 (by decide)
  have c2 := col 2 (by decide)
  have s (i : Fin 4) (hi : i ≠ 3) := congrArg (fun A : M 4 4 => A i 3) hs
  have e0 := s 0 (by decide)
  have e1 := s 1 (by decide)
  have e2 := s 2 (by decide)
  norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
    c0,c1,c2,hn,sym 0 1,sym 1 2,sym 2 0] at e0 e1 e2
  obtain ⟨b,c,h⟩ := cyclic_phase (H 0 1) (H 1 2) (H 2 0)
    (by rw [Complex.star_def]; linear_combination 2*e0) (by rw [Complex.star_def]; linear_combination 2*e1)
    (by rw [Complex.star_def]; linear_combination 2*e2) (ho 0 1 (by decide))
  have eq : H = !![1, H 0 1, star (H 0 1), 1/2;
    star (H 0 1), 1, H 0 1, 1/2;
    H 0 1, star (H 0 1), 1, 1/2;
    1/2, 1/2, 1/2, 1] := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [hn,c0,c1,c2,sym 0 1,sym 1 2,
      sym 2 0,sym 0 3,sym 1 3,sym 2 3,b,c]
  rw [eq]
  rcases h with h|h
  · left; rw [h]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [contactGram,Matrix.one_apply] <;> ring
  · right; rw [h]
    have tt : (starRingEnd ℂ) 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [contactGram,Matrix.one_apply,tt] <;> ring

/-- The two possible Gram matrices at equality with phases fixed by the fourth column. -/
theorem contact_unique {z : Data} (hz : z ∈ feasible) (hd : defect critical z = 0)
    (hg : ∀ i : Fin 4, i ≠ 3 → 0 < fullGram z.1 i 3) :
    fullGram z.1 = contactGram ∨ fullGram z.1 = contactGram.map star := by
  obtain ⟨hs,ho⟩ := contact_identities hz hd
  refine contact_classify ?_ ?_ hs ho hg
  · change (fullGram z.1)ᴴ = fullGram z.1
    simp [fullGram]
  · intro i
    rw [fullGram,Matrix.smul_apply,diag_weighted.mp hz.1,smul_eq_mul]
    norm_num

end
end Birrell.Decode
