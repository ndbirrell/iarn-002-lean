module

public import Birrell.CycEntries
public import Birrell.CycBinary

/-! Change the original amplitudes and readouts together in the original space. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross.Cyc
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {X W : M d 4} {u : Fin 4 → ℂ}

/-- The four unit columns of Ψ in Paper 1. -/
def normalized (X : M d 4) : Prop := ∀ i, (Xᴴ * X) i i = 1

def unitForm (W : M d 4) : M d 4 := (2:ℂ) • W

theorem unit_gram (W : M d 4) :
    (unitForm W)ᴴ * unitForm W = (4:ℂ) • (Wᴴ * W) := by
  simp only [unitForm,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num

theorem unit_iff (W : M d 4) : normalized (unitForm W) ↔ WeightedFour W := by
  rw [normalized,diag_weighted,unit_gram]
  apply forall_congr'
  intro i
  rw [Matrix.smul_apply,smul_eq_mul,eq_div_iff (by norm_num : (4:ℂ) ≠ 0),mul_comm]

theorem unit_states (W : M d 4) : pureLetters (unitForm W) = physical W := by
  funext i
  ext a b : 2
  simp [pureLetters,unitForm,physical]
  ring

theorem unit_score (W : M d 4) (O : Fin 3 → M d d) :
    success O (pureLetters (unitForm W)) = pureScore W O := by
  have h : withPrior (physical W) = pureLetters W := by
    funext i
    norm_num [withPrior,physical,smul_smul]
  rw [success,unit_states,h]
  rfl

theorem as_unit (X : M d 4) : ∃ W : M d 4, X = unitForm W :=
  ⟨(2:ℂ)⁻¹ • X, (smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0) X).symm⟩

/-- Column permutation followed by multiplication by unit-modulus phases. -/
def reorder (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ) (X : M d 4) :=
  X.submatrix id σ * Matrix.diagonal u

theorem reorder_gram (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ) (X : M d 4) :
    (reorder σ u X)ᴴ * reorder σ u X = gauge σ u (Xᴴ * X) := by
  have h : (X.submatrix id σ)ᴴ * X.submatrix id σ = (Xᴴ*X).submatrix σ σ := by
    ext i j : 2
    simp [Matrix.mul_apply]
  rw [reorder,gauge,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (X.submatrix id σ)ᴴ,h]

theorem reorder_unit (σ : Equiv.Perm (Fin 4)) (hu : phases u) (h : normalized X) :
    normalized (reorder σ u X) := by
  unfold normalized
  rw [reorder_gram]
  exact gauge_diag h σ hu

theorem reorder_state (σ : Equiv.Perm (Fin 4)) (hu : phases u) (X : M d 4) (i) :
    pureLetters (reorder σ u X) i = pureLetters X (σ i) := by
  ext a b : 2
  simp only [pureLetters,reorder,of_apply,mul_diagonal,submatrix_apply,id_eq,star_mul]
  calc
    _ = X a (σ i)*(star (u i)*u i)*star (X b (σ i)) := by ring
    _ = _ := by rw [hu i,mul_one]

theorem reorder_success (σ : Equiv.Perm (Fin 4)) (hu : phases u) (X : M d 4)
    {O : Fin 3 → M d d} (ho : ∀ j, BinaryObservable (O j)) :
    ∃ F : Fin 3 → M d d, (∀ j, BinaryObservable (F j)) ∧
      success F (pureLetters (reorder σ u X)) = success O (pureLetters X) := by
  obtain ⟨F,π,hf,e⟩ := responses_permute (withPrior (pureLetters X)) σ ho
  have h : withPrior (pureLetters (reorder σ u X)) = withPrior (pureLetters X) ∘ σ := by
    funext i
    rw [withPrior,reorder_state σ hu]
    rfl
  exact ⟨F,hf,by simp only [success,h,e,Equiv.sum_comp π (response (withPrior (pureLetters X)) O)]⟩

theorem reorder_cost (σ : Equiv.Perm (Fin 4)) (hu : phases u) (X : M d 4) (P : M d d) :
    paperCost P (pureLetters (reorder σ u X)) = paperCost P (pureLetters X) := by
  simp only [paperCost,reorder_state σ hu,Equiv.sum_comp σ (pureLetters X)]

theorem reorder_loss (σ : Equiv.Perm (Fin 4)) (hu : phases u) (X : M d 4) (D : Fin 4 → M d d) :
    matchLoss (pureLetters (reorder σ u X)) (D ∘ σ) = matchLoss (pureLetters X) D := by
  simp only [matchLoss,reorder_state σ hu,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => (D i * pureLetters X i).trace.re)

theorem reorder_exclusion (σ : Equiv.Perm (Fin 4)) {D : Fin 4 → M d d}
    (hd : NullExclusion D) : NullExclusion (D ∘ σ) := by
  obtain ⟨m,hm⟩ := hd.2.2
  exact ⟨fun i => hd.1 (σ i),(Equiv.sum_comp σ D).trans hd.2.1,
    σ.symm m,by simp [hm]⟩

end
end Birrell.Decode.Cross.Cyc
