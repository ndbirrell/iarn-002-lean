module

public import Birrell.AvgBase
public import Birrell.ComparisonDecoder

/-! Minimum sum of conditional exclusion errors for a fixed pair of labels. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {i j : Fin 4} {ρ D : Fin 4 → M d d}

def Selected (i j : Fin 4) (D : Fin 4 → M d d) : Prop :=
  (∀ a, (D a).PosSemidef) ∧ (∑ a,D a) = 1 ∧ ∀ a, a ≠ i → a ≠ j → D a = 0

theorem selected_outputs (h : Selected i j D) : PerInput.outputs 2 D := by
  refine ⟨h.1,h.2.1,{i,j},?_,?_⟩
  · by_cases hij : i = j <;> simp [hij]
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
    exact h.2.2 a ha.1 ha.2

private theorem sum_two {α : Type} [AddCommMonoid α] (f : Fin 4 → α)
    (hij : i ≠ j) (h : ∀ a, a ≠ i → a ≠ j → f a = 0) :
    ∑ a, f a = f i + f j := by
  have s : ({i,j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset s,Finset.sum_insert (by simp [hij]),Finset.sum_singleton]
  intro a _ ha
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  exact h a ha.1 ha.2

private theorem complementary (hij : i ≠ j) (hd : Selected i j D) :
    BinaryEffects (D j) (D i) := by
  refine ⟨hd.1 _,hd.1 _,?_⟩
  rw [add_comm,← sum_two D hij hd.2.2,hd.2.1]

/-- The binary sign observable tests the difference in the opposite order
to the two conditional errors. The loss sums both errors without averaging. -/
theorem pair_identity (hρ : ∀ a, Density (ρ a)) (hij : i ≠ j) (hd : Selected i j D) :
    matchLoss ρ D = 1 - ((D j - D i) * (ρ i - ρ j)).trace.re / 2 := by
  have e (a : Fin 4) : (D j * ρ a).trace.re + (D i * ρ a).trace.re = 1 := by
    rw [← Complex.add_re,← trace_add,← Matrix.add_mul,(complementary hij hd).2.2,
      Matrix.one_mul,(hρ a).2,Complex.one_re]
  rw [matchLoss,sum_two _ hij (fun a hi hj => by rw [hd.2.2 a hi hj,Matrix.zero_mul,trace_zero,
    Complex.zero_re])]
  simp only [Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  linarith [e i,e j]

/-- Spectral sign completion attains the optimum on the original space,
including the case of coincident states. -/
theorem pair_min (hρ : ∀ a, Density (ρ a)) (hij : i ≠ j) :
    IsLeast {l : ℝ | ∃ D, Selected i j D ∧ l = matchLoss ρ D}
      (1 - traceNorm (ρ i - ρ j)/2) := by
  have herm := (hρ i).1.isHermitian.sub (hρ j).1.isHermitian
  constructor
  · obtain ⟨E,F,hb,he⟩ := attaining_pair herm
    let D := fun a : Fin 4 => if a=i then F else if a=j then E else 0
    have di : D i = F := by simp [D]
    have dj : D j = E := by simp [D,hij.symm]
    have hz (a : Fin 4) (hi : a ≠ i) (hj : a ≠ j) : D a = 0 := by simp [D,hi,hj]
    have hd : Selected i j D := by
      refine ⟨fun a => ?_,?_,hz⟩
      · unfold D
        split
        · exact hb.2.1
        split
        · exact hb.1
        · exact PosSemidef.zero
      · rw [sum_two D hij hz,di,dj,add_comm,hb.2.2]
    exact ⟨D,hd,by rw [pair_identity hρ hij hd,di,dj,he]⟩
  · rintro _ ⟨D,hd,rfl⟩
    rw [pair_identity hρ hij hd]
    linarith only [trace_le_traceNorm herm (complementary hij hd).bounded]

end
end Birrell.Decode.Few
