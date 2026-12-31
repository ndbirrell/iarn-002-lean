module

public import Birrell.ClassPerfect

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

private def lab : Fin 6 → Fin 4 := ![0,1,2,2,3,3]
private def wt : Fin 6 → ℂ := ![1,1,1/2,1/2,1/2,1/2]
private def mask : Fin 6 → ℂ := ![1,1,0,0,0,0]
private def alphabet (i : Fin 4) : M 6 6 :=
  Matrix.diagonal fun k => if lab k = i then wt k else 0
private def measureBit (j : Fin 3) : M 6 6 :=
  Matrix.diagonal fun k => ((signD j (lab k)):ℂ)
private def plane : M 6 6 := Matrix.diagonal mask

private theorem density (i : Fin 4) : Density (alphabet i) := by
  constructor
  · apply posSemidef_diagonal_iff.mpr
    intro k
    have h : 0 ≤ wt k := by
      fin_cases k <;> norm_num [wt,Complex.nonneg_iff]
    exact ite_nonneg h le_rfl
  · rw [alphabet,trace_diagonal]
    fin_cases i <;> norm_num [Fin.sum_univ_succ,wt,lab]

private theorem ranks (i : Fin 4) : (alphabet i).rank = if i.val < 2 then 1 else 2 := by
  classical
  rw [alphabet,rank_diagonal,Fintype.card_subtype]
  have e : (Finset.univ.filter fun k => (if lab k = i then wt k else 0) ≠ 0) =
      Finset.univ.filter fun k => lab k = i := by
    ext k
    have h : wt k ≠ 0 := by fin_cases k <;> norm_num [wt]
    by_cases a : lab k = i <;> simp [a,h]
  rw [e]
  fin_cases i <;> decide

private theorem chosen : IsStarProjection plane := by
  constructor
  · change plane*plane=plane
    rw [plane,diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext k
    fin_cases k <;> norm_num [mask]
  · change planeᴴ=plane
    rw [plane,diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext k
    fin_cases k <;> norm_num [mask]

private theorem ranked : plane.rank=2 := by
  have h := projection_rank_trace chosen
  have t : plane.trace.re = 2 := by norm_num [plane,trace_diagonal,mask,Fin.sum_univ_succ]
  exact_mod_cast (h.symm.trans t)

private theorem bit (j : Fin 3) : BinaryObservable (measureBit j) := by
  apply reflection_observable
  · change (measureBit j)ᴴ=measureBit j
    simp [measureBit,diagonal_conjTranspose]
  · rw [measureBit,diagonal_mul_diagonal]
    have s : ∀ i : Fin 4, signD j i * signD j i=1 := by
      intro i; fin_cases j <;> fin_cases i <;> norm_num [signD]
    rw [← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    exact_mod_cast s (lab i)

private theorem exact_bits : Perfect (fun _ => 1) alphabet measureBit := by
  intro j i
  rw [measureBit,alphabet,diagonal_mul_diagonal,← diagonal_smul]
  apply congrArg Matrix.diagonal
  funext k
  by_cases e : lab k = i <;> simp [e]

private theorem top (i : Fin 4) : (plane * alphabet i).trace.re =
    if i.val < 2 then 1 else 0 := by
  rw [plane,alphabet,diagonal_mul_diagonal,trace_diagonal]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,mask,wt,lab]

/-- Two orthogonal pure letters inside the plane and two rank-two states
in its complement give perfect decoding at mean leakage one half.
The latter letters have leakage one, so the same plane fails the caps. -/
theorem mixed_endpoint_example :
    ∃ (ρ : Fin 4 → M 6 6) (P : M 6 6) (O : Fin 3 → M 6 6),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank=2 ∧
      (∀ j, BinaryObservable (O j)) ∧ response (withPrior ρ) O = (fun _ => 1) ∧
      paperCost P ρ = 1/2 ∧ (∀ i, (ρ i).rank = if i.val < 2 then 1 else 2) ∧
      (∀ i, (P*ρ i).trace.re = if i.val < 2 then 1 else 0) ∧
      ¬ (∀ i, 1-(P*ρ i).trace.re ≤ 1/2) := by
  refine ⟨alphabet,plane,measureBit,density,chosen,ranked,bit,
    (perfect_iff density bit (b:=fun _ => 1) (by simp)).mpr exact_bits,?_,ranks,top,?_⟩
  · rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum,Fin.sum_univ_four]
    norm_num [top]
  · intro h
    have x := h 2
    norm_num [top] at x

end
end Birrell.Decode.Classify

