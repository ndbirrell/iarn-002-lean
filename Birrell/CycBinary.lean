module

public import Birrell.CrossFamily

/-! Arbitrary binary readouts under permutation of the four inputs. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross.Cyc
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Swapping two labels permutes the three partitions into two pairs.
Each pair of complementary transpositions induces the same permutation. -/
private def questions (i k : Fin 4) : Equiv.Perm (Fin 3) :=
  let a := Equiv.swap (1 : Fin 3) 2
  let b := Equiv.swap (0 : Fin 3) 2
  let c := Equiv.swap (0 : Fin 3) 1
  ![![1,a,b,c],![a,1,c,b],![b,c,1,a],![c,b,a,1]] i k

private def flip (i k : Fin 4) (j : Fin 3) : Bool :=
  (i == 0 && k != 0 && k != j.succ) || (k == 0 && i != 0 && i != j.succ)

set_option maxHeartbeats 950000 in
private theorem swap_walsh {α : Type} [AddCommGroup α] (Z : Fin 4 → α)
    (i k : Fin 4) (j : Fin 3) :
    walsh (Z ∘ Equiv.swap i k) j =
      if flip i k j then -walsh Z (questions i k j) else walsh Z (questions i k j) := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [walsh,questions,flip,Equiv.swap_apply_def] <;> abel

/-- Even for nonoptimal readouts each individual response is retained,
up to the permutation of questions. -/
theorem responses_permute {d : ℕ} (Z : Fin 4 → M d d) (σ : Equiv.Perm (Fin 4))
    {O : Fin 3 → M d d} (ho : ∀ j, BinaryObservable (O j)) :
    ∃ (F : Fin 3 → M d d) (π : Equiv.Perm (Fin 3)), (∀ j, BinaryObservable (F j)) ∧
      ∀ j, response (Z ∘ σ) F j = response Z O (π j) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨O,1,ho,fun _ => rfl⟩
  | mul_swap σ i k _ ih =>
    obtain ⟨G,π,hg,e⟩ := ih
    refine ⟨fun j => if flip i k j then -G (questions i k j) else G (questions i k j),
      π * questions i k,fun j => ?_,fun j => ?_⟩
    · dsimp only
      split
      · exact ⟨(hg _).1.neg,by rw [norm_neg]; exact (hg _).2⟩
      · exact hg _
    · rw [Equiv.Perm.mul_apply,← e]
      change response ((Z ∘ σ) ∘ Equiv.swap i k) _ j = _
      unfold response
      rw [swap_walsh]
      dsimp only
      split <;> simp

theorem binary_permute {d : ℕ} {W X : M d 4} (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, pureLetters X i = pureLetters W (σ i))
    {O : Fin 3 → M d d} (ho : ∀ j, BinaryObservable (O j)) :
    ∃ F : Fin 3 → M d d, (∀ j, BinaryObservable (F j)) ∧ pureScore X F = pureScore W O := by
  obtain ⟨F,π,hf,e⟩ := responses_permute (pureLetters W) σ ho
  refine ⟨F,hf,?_⟩
  have he : pureLetters X = pureLetters W ∘ σ := funext h
  simp only [pureScore,he,e,Equiv.sum_comp π (response (pureLetters W) O)]

end
end Birrell.Decode.Cross.Cyc
