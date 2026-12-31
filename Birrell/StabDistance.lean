module

public import Birrell.StabIntegral
public import Birrell.StabLeast
public import Birrell.StabWitness
public import Birrell.ExRecovery
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

open scoped ENNReal

/-- Euclidean distance in the three response coordinates. -/
def biasDistance (e : ℝ) (v : Fin 3 → ℝ) :=
  Real.sqrt (∑ j, (v j-C e)^2)

theorem deficit_distance {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) (v : Fin 3 → ℝ) :
    stabilityDeficit e v ≤ 2*C e*Real.sqrt 3*biasDistance e v := by
  have h : (∑ j, (C e-v j)) ≤ Real.sqrt 3*biasDistance e v := by
    apply le_of_sq_le_sq _ (by unfold biasDistance; positivity)
    rw [biasDistance,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0-v 1),sq_nonneg (v 1-v 2),sq_nonneg (v 0-v 2)]
  have m := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (C_pos lo hi).le)
  simp only [Fin.sum_univ_three] at m
  unfold stabilityDeficit meanBias
  rw [Fin.sum_univ_three]
  linarith

theorem distance_upper (ν : Budget) {E : ℝ} (hi : E < 1/2) :
    validWith ν biasDistance E (stabK E * (2*Real.sqrt 3)) := by
  intro e lo le b u h
  apply (stability_upper ν hi e lo le b u h).trans
  rw [mul_assoc (stabK E) (2*Real.sqrt 3)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (deficit_distance lo (le.trans hi.le) b).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (by linarith [C_le lo (le.trans hi.le)] : 2*C e ≤ 2) (Real.sqrt_nonneg _)

/-- Mix the three square strategies uniformly, retaining their common
tuple error and obtaining the same bias in every coordinate. -/
theorem symmetric_square (ν : Budget) {e : ℝ} (lo : 0 ≤ e) (hi : e < 1/2) :
    refinedLaw ν 1 e (fun _ => squareBias e) ((1-2*e)^2/3) := by
  let μ : Measure (Fin 3) := (3:ℝ≥0∞)⁻¹ • Measure.count
  let _ : IsProbabilityMeasure μ := ⟨by
    norm_num [μ,smul_apply,Measure.count_univ,ENNReal.inv_mul_cancel]⟩
  refine ⟨Fin 3,inferInstance,μ,inferInstance,fun _ => e,squareVector e,
    fun _ => (1-2*e)^2/3,integrable_const _,fun _ => Integrable.of_finite,
    aestronglyMeasurable_const,Eventually.of_forall (square_seed ν lo hi),fun _ => ?_,?_,?_⟩
  · simp
  · funext j
    unfold avg μ
    rw [integral_smul_measure,integral_count]
    have symm (i : Fin 3) : squareVector e i j = squareVector e j i := by
      simp only [squareVector,eq_comm (a := j)]
    simp only [symm]
    rw [← square_mean e j,meanBias]
    norm_num
    ring
  · simp

theorem symmetric_distance {e : ℝ} (lo : 0 ≤ e) (hi : e < 1/2) :
    0 < biasDistance e (fun _ => squareBias e) ∧
    2*C e*Real.sqrt 3*biasDistance e (fun _ => squareBias e) =
      6*C e*(C e-squareBias e) := by
  have diff := pos_of_mul_pos_right (square_deficit_pos lo hi)
    (mul_nonneg (by norm_num) (C_pos lo hi.le).le)
  have eq : biasDistance e (fun _ => squareBias e) = Real.sqrt 3 * (C e-squareBias e) := by
    rw [biasDistance,Fin.sum_univ_three]
    rw [show (squareBias e-C e)^2+(squareBias e-C e)^2+(squareBias e-C e)^2 =
      3*(C e-squareBias e)^2 by ring, Real.sqrt_mul (by norm_num),Real.sqrt_sq diff.le]
  rw [eq]
  exact ⟨by positivity,by
    rw [← mul_assoc,mul_assoc (2*C e), ← sq,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring⟩

end
end Birrell.Decode
