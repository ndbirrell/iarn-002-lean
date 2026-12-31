module

public import Birrell.ExModel
public import Birrell.ExCompress

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Four times the input weights. The omitted label m is distinguished. -/
def wt (τ : ℝ) (m i : Fin 4) := 1-τ+if i=m then 4*τ else 0

theorem wt_sum (τ : ℝ) (m : Fin 4) : ∑ i, wt τ m i = 4 := by
  simp [wt,Finset.sum_add_distrib]

theorem wt_pos {τ : ℝ} (hl : -1/3 < τ) (hr : τ < 1) (m i : Fin 4) :
    0 < wt τ m i := by unfold wt;split <;> linarith

def charge (P : Mat) (ρ : Fin 4 → Mat) (τ : ℝ) (m : Fin 4) :=
  1 - ∑ i, wt τ m i * (P * withPrior ρ i).trace.re

omit [DecidableEq ι] in
theorem charge_eq (P : Mat) (ρ : Fin 4 → Mat) (τ : ℝ) (m : Fin 4) :
    charge P ρ τ m = (1-τ)*paperCost P ρ + τ*(1-(P*ρ m).trace.re) := by
  rw [charge,paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
  have h (i) : (P*withPrior ρ i).trace.re = (P*ρ i).trace.re/4 := by
    simp [withPrior,Matrix.mul_smul];ring
  simp only [h,wt,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,← Finset.mul_sum,← Finset.sum_div]
  ring

omit [DecidableEq ι] in
theorem charge_cap {P : Mat} {ρ : Fin 4 → Mat} {e τ : ℝ}
    (cap : ∀ i, 1-(P*ρ i).trace.re ≤ e) (hl : -1/3 < τ) (hr : τ < 1) (m : Fin 4) :
    charge P ρ τ m ≤ e := by
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (cap i) (wt_pos hl hr m i).le)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul,wt_sum] at le
  have h (i) : wt τ m i * (P*withPrior ρ i).trace.re =
      wt τ m i * (P*ρ i).trace.re/4 := by
    simp [withPrior,Matrix.mul_smul];ring
  simp only [charge,h,← Finset.sum_div]
  linarith

omit [DecidableEq ι] in
theorem ordered_scaled {A : Matrix ι (Fin 4) ℂ} (ha : (A*Aᴴ).trace=1) :
    ∃ (q a b : ℝ) (V : unitary (M 4 4)), Ordered q a b ∧
      Aᴴ*A = spectralMat V (spec q a b) := by
  obtain ⟨V,s,h,m,n⟩ := Monitor.density_spectrum_sorted
    (ρ := Aᴴ*A) ⟨posSemidef_conjTranspose_mul_self _,by rw [trace_mul_comm,ha]⟩
  have tot := ha
  rw [trace_mul_comm,h,spectral_trace,Fin.sum_univ_four] at tot
  have t := congrArg Complex.re tot
  simp only [Complex.ofReal_re,Complex.one_re] at t
  have x := m (show (0:Fin 4) ≤ 1 by decide)
  have y := m (show (1:Fin 4) ≤ 2 by decide)
  have z := m (show (2:Fin 4) ≤ 3 by decide)
  refine ⟨s 2+s 3,s 0-s 1,s 2-s 3,V,?_,?_⟩
  · constructor <;> linarith [(n 2).1,(n 3).1]
  · rw [h]; congr 1
    funext i
    fin_cases i <;> simp [spec] <;> linarith


variable {τ : ℝ} {m : Fin 4}

/-- Change the column lengths for the plane comparison, then undo the
scaling before comparing the actual measurements. -/
theorem scaled_cost (hl : -1/3 < τ) (hr : τ < 1) (m : Fin 4)
    (P : Mat) (A : Matrix ι (Fin 4) ℂ) :
    charge P (fun i => (4:ℂ) • pureLetters A i) τ m =
      projectorCost P (A*scaled (wt τ m)*(A*scaled (wt τ m))ᴴ) := by
  let w := wt τ m
  have nn (i) := (wt_pos hl hr m i).le
  have term (i) : pureLetters (A*scaled w) i = (w i:ℂ) • pureLetters A i := by
    ext a b : 2
    simp only [pureLetters,scaled,of_apply,mul_diagonal,star_mul,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_apply,smul_eq_mul]
    have t : (↑(Real.sqrt (w i)) : ℂ)*↑(Real.sqrt (w i)) = ↑(w i) := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt (nn i)]
    conv_rhs => rw [← t]
    ring
  rw [charge,projectorCost,← pure_mean,Matrix.mul_sum,trace_sum,Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [term]
  simp [withPrior,smul_smul,w]

theorem scaled_reduce (hl : -1/3 < τ) (hr : τ < 1) (m : Fin 4)
    {P : Mat} (hp : IsStarProjection P) (rank : P.rank = 2)
    {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    ∃ (T : Matrix ι (Fin 4) ℂ) (X : M 4 4), ‖T‖ ≤ 1 ∧ T*X=A ∧ Tᴴ*A=X ∧
      WeightedFour X ∧ charge J (letters4 X) τ m ≤
        charge P (fun i => (4:ℂ) • pureLetters A i) τ m := by
  let w := wt τ m
  let U := scaled w
  let B := A*U
  have nn (i) := (wt_pos hl hr m i).le
  have tr : (B*Bᴴ).trace=1 := by
    rw [trace_mul_comm]
    unfold B U
    rw [conjTranspose_mul,scaled_herm,← Matrix.mul_assoc,Matrix.mul_assoc (scaled w) Aᴴ A]
    simp only [Matrix.trace,diag_apply,scaled,mul_diagonal,
      diagonal_mul,diag_weighted.mp ha]
    have s (i) : (↑(Real.sqrt (w i)) : ℂ)*(1/4)*↑(Real.sqrt (w i))=↑(w i)/4 := by
      rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (nn i)]
      ring
    simp only [s,← Finset.sum_div,← Complex.ofReal_sum,w,wt_sum];norm_num
  obtain ⟨q,a,b,V,ho,he⟩ := ordered_scaled tr
  obtain ⟨T,ht,e,f⟩ := transport ho.nn he
  let Y := frame V (spec q a b)
  let L : M 4 4 := Matrix.diagonal fun i => (↑(Real.sqrt (w i)):ℂ)⁻¹
  have ul : U*L=1 ∧ L*U=1 := by
    have n (i) : (↑(Real.sqrt (w i)):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (wt_pos hl hr m i)).ne'
    simp [U,scaled,L,diagonal_mul_diagonal,n]
  let X := Y*L
  have g : T*X=A := by
    rw [show X = frame V (spec q a b)*L from rfl,← Matrix.mul_assoc,e]
    simp only [B,Matrix.mul_assoc,ul.1,Matrix.mul_one]
  have h : Tᴴ*A=X := by
    have v := congrArg (fun H : M 4 4 => H*L) f
    simpa only [B,Matrix.mul_assoc,ul.1,Matrix.mul_one] using v
  refine ⟨T,X,ht,g,h,?_,?_⟩
  · have eq : Aᴴ*A=Xᴴ*X := by
      calc
        _ = Aᴴ*(T*X) := by rw [g]
        _ = Xᴴ*X := by rw [← Matrix.mul_assoc,← h,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [diag_weighted,← eq];exact diag_weighted.mp ha
  · change charge J (fun i => (4:ℂ) • pureLetters X i) τ m ≤ _
    rw [scaled_cost hl hr,scaled_cost hl hr,show X*scaled (wt τ m)=frame V (spec q a b) by
      change Y*L*U=Y
      rw [Matrix.mul_assoc,ul.2,Matrix.mul_one],J_cost V ho]
    exact (plane_bound ho ht hp rank.le e).1

end
end Birrell.Decode
