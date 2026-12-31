module

public import Birrell.StabModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

/-- Version with a variable deficit, for comparison of stability constants. -/
def validWith (ν : Budget) (f : ℝ → (Fin 3 → ℝ) → ℝ) (E K : ℝ) : Prop :=
  ∀ e : ℝ, 0 ≤ e → e ≤ E → ∀ (b : Fin 3 → ℝ) (u : ℝ),
    refinedLaw ν 1 e b u → u ≤ K*f e b

def bestWith (ν : Budget) (f : ℝ → (Fin 3 → ℝ) → ℝ) (E : ℝ) :=
  sInf {K : ℝ | validWith ν f E K}

/-- A single endpoint law with positive deficit bounds the infimum below.
It is attained, even if other laws have zero deficit. -/
theorem bestWith_spec {ν : Budget} {f : ℝ → (Fin 3 → ℝ) → ℝ}
    {E U N : ℝ} {v : Fin 3 → ℝ} (lo : 0 ≤ E)
    (hU : validWith ν f E U) (hw : refinedLaw ν 1 E v N) (hp : 0 < f E v) :
    IsLeast {K : ℝ | validWith ν f E K} (bestWith ν f E) ∧
    N / f E v ≤ bestWith ν f E ∧ bestWith ν f E ≤ U := by
  let s := {K : ℝ | validWith ν f E K}
  have ne : s.Nonempty := ⟨U,hU⟩
  have lower : N / f E v ∈ lowerBounds s :=
    fun _ hk => (div_le_iff₀ hp).mpr (hk E lo le_rfl v N hw)
  have bd : BddBelow s := ⟨_,lower⟩
  have upper : bestWith ν f E ≤ U := csInf_le bd hU
  refine ⟨⟨?_,fun _ hk => csInf_le bd hk⟩,le_csInf ne lower,upper⟩
  intro e he hE b u hu
  rcases lt_or_ge 0 (f e b) with pos|neg
  · apply (div_le_iff₀ pos).mp
    exact le_csInf ne fun _ hk => (div_le_iff₀ pos).mpr (hk e he hE b u hu)
  · exact (hU e he hE b u hu).trans (mul_le_mul_of_nonpos_right upper neg)

theorem eventually_budget :
    ∀ᶠ E : ℝ in 𝓝[<] (1/2 : ℝ), 0 ≤ E ∧ E < 1/2 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with E h l
  exact ⟨le_of_lt l,h⟩

end
end Birrell.Decode
