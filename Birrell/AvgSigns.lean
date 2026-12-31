module

public import Birrell.ExModel

/-! Independent uniform shared sign pair in Paper 1. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Translation by a sign pair, ordered (++), (+−), (−+), (−−). -/
def shift (g : Fin 4) : Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2] g

theorem shift_comm (g i : Fin 4) : shift g i = shift i g := by
  fin_cases g <;> fin_cases i <;> rfl

theorem shift_sum (t : Fin 4 → ℝ) (i : Fin 4) :
    ∑ g, t (shift g i) = ∑ g, t g := by
  simp_rw [fun g => shift_comm g i]
  exact Equiv.sum_comp (shift i) t

theorem character (j : Fin 3) (g i : Fin 4) :
    signD j (shift g i) = signD j g * signD j i := by
  fin_cases j <;> fin_cases g <;> fin_cases i <;>
    norm_num [shift,signD,Equiv.swap_apply_def]

variable {d : ℕ}

private theorem signed_sum (Z : Fin 4 → M d d) (j : Fin 3) :
    walsh Z j = ∑ i, signD j i • Z i := by
  fin_cases j <;> simp [walsh,Fin.sum_univ_four,signD] <;> abel

theorem shifted_walsh (Z : Fin 4 → M d d) (g : Fin 4) (j : Fin 3) :
    signD j g • walsh (Z ∘ shift g) j = walsh Z j := by
  simp only [signed_sum,Finset.smul_sum,smul_smul,Function.comp_apply,← character]
  exact Equiv.sum_comp (shift g) (fun i => signD j i • Z i)

/-- Multiply the answer to the very same question by its character at g. -/
def answers (O : Fin 3 → M d d) (g : Fin 4) (j : Fin 3) :=
  signD j g • O j

theorem answers_valid {O : Fin 3 → M d d} (ho : ∀ j, BinaryObservable (O j))
    (g : Fin 4) (j : Fin 3) : BinaryObservable (answers O g j) := by
  have h : signD j g = 1 ∨ signD j g = -1 := by
    fin_cases j <;> fin_cases g <;> simp [signD]
  unfold answers
  rcases h with h|h
  · rw [h,one_smul]
    exact ho j
  · rw [h,neg_smul,one_smul]
    exact ⟨(ho j).1.neg,by rw [norm_neg];exact (ho j).2⟩

theorem responses_fixed (ρ : Fin 4 → M d d) (O : Fin 3 → M d d) (g : Fin 4) :
    response (withPrior (ρ ∘ shift g)) (answers O g) = response (withPrior ρ) O := by
  funext j
  change ((answers O g j) * walsh (withPrior ρ ∘ shift g) j).trace.re = _
  rw [answers,Matrix.smul_mul,← Matrix.mul_smul,shifted_walsh]
  rfl

/-- Every signed bias and the sum of conditional exclusion errors are
unchanged for each value of the extra shared sign pair. -/
theorem symmetries (ρ : Fin 4 → M d d) {O : Fin 3 → M d d} {D : Fin 4 → M d d}
    {k : Count} (ho : ∀ j, BinaryObservable (O j)) (hd : valid k D) (g : Fin 4) :
    ∃ F : Fin 3 → M d d, (∀ j, BinaryObservable (F j)) ∧ valid k (D ∘ shift g) ∧
    response (withPrior (ρ ∘ shift g)) F = response (withPrior ρ) O ∧
    matchLoss (ρ ∘ shift g) (D ∘ shift g) = matchLoss ρ D := by
  refine ⟨answers O g,answers_valid ho g,
    ⟨fun i => hd.1 _,(Equiv.sum_comp (shift g) D).trans hd.2.1,?_⟩,
    responses_fixed ρ O g,Equiv.sum_comp (shift g) (fun i => (D i * ρ i).trace.re)⟩
  intro hk
  obtain ⟨m,hm⟩ := hd.2.2 hk
  exact ⟨(shift g).symm m,by simp [hm]⟩

end
end Birrell.Decode.PerInput
