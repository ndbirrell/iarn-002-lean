module

public import Birrell.AvgBase
public import Birrell.AttLaw

/-! Adjoining an independent uniformly distributed sign pair. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

/-- Four equiprobable copies of the original seed space. -/
def uniform (μ : Measure Ω) : Measure (Fin 4 × Ω) :=
  Measure.sum fun g => ENNReal.ofReal (1/4) • μ.map (Prod.mk g)

/-- The sign draw is independent of the original seed, also on nonatomic spaces. -/
theorem independent (μ : Measure Ω) (g : Fin 4) {s : Set Ω} (hs : MeasurableSet s) :
    uniform μ ({g} ×ˢ s) = ENNReal.ofReal (1/4) * μ s := by
  have a (i : Fin 4) : (Prod.mk i) ⁻¹' ({g} ×ˢ s) = if i = g then s else ∅ := by
    ext x
    by_cases h : i = g <;> simp [h]
  have m := (measurableSet_singleton g).prod hs
  rw [uniform,Measure.sum_apply _ m,tsum_fintype]
  simp only [smul_apply,smul_eq_mul,
    Measure.map_apply (measurableEmbedding_prodMk_left _).measurable m,a]
  rw [Finset.sum_eq_single g]
  · simp
  · intro i _ h
    simp [h]
  · simp

theorem uniform_prob (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (uniform μ) := by
  constructor
  rw [uniform,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,smul_eq_mul,
    Measure.map_apply (measurableEmbedding_prodMk_left _).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by norm_num)]
  norm_num

theorem uniform_ae {μ : Measure Ω} {p : Fin 4 × Ω → Prop}
    (h : ∀ g, ∀ᵐ w ∂μ, p (g,w)) : ∀ᵐ z ∂uniform μ, p z := by
  refine Measure.ae_sum_iff.mpr fun i => ?_
  apply Measure.ae_smul_measure
  exact (measurableEmbedding_prodMk_left i).ae_map_iff.mpr (h i)

theorem uniform_integral {μ : Measure Ω} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Fin 4 × Ω → E}
    (hi : ∀ g, Integrable (fun w => f (g,w)) μ) :
    Integrable f (uniform μ) ∧
    (∫ z, f z ∂uniform μ) = (1/4:ℝ) • ∑ g, ∫ w, f (g,w) ∂μ := by
  have u : Integrable f (uniform μ) := by
    refine integrable_sum_measure (fun i => ?_) (hasSum_fintype _).summable
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact (measurableEmbedding_prodMk_left i).integrable_map_iff.mpr (hi i)
  refine ⟨u,?_⟩
  unfold uniform at u ⊢
  rw [integral_sum_measure u,tsum_fintype,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),
    (measurableEmbedding_prodMk_left i).integral_map]

end
end Birrell.Decode.PerInput
