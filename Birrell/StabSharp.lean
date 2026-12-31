module

public import Birrell.StabIntegral
public import Birrell.StabLeast
public import Birrell.StabWitness

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

/-- Lower bound forced by a single square at the right endpoint. -/
def squareRatio (E : ℝ) :=
  ((1-2*E)^2/3) / (6*C E*(C E-squareBias E))

theorem optimalStability_spec (ν : Budget) {E : ℝ} (lo : 0 ≤ E) (hi : E < 1/2) :
    IsLeast {K : ℝ | admissibleStability ν E K} (optimalStability ν E) ∧
    squareRatio E ≤ optimalStability ν E ∧ optimalStability ν E ≤ stabK E := by
  have z : 0 < stabilityDeficit E (squareVector E 0) := by
    rw [stabilityDeficit,square_mean]
    exact square_deficit_pos lo hi
  have h := bestWith_spec (f := stabilityDeficit) lo
    (stability_upper ν hi) ((square_seed ν lo hi 0).single le_rfl) z
  rw [stabilityDeficit,square_mean] at h
  exact h

theorem scaled_square_limit :
    Tendsto (fun E : ℝ => (1-2*E)^2 * squareRatio E)
      (𝓝[<] (1/2 : ℝ)) (𝓝 8) := by
  have l : Tendsto (fun E : ℝ => (1/3) / (6*C E*(C E-squareBias E)/(1-2*E)^4))
      (𝓝[<] (1/2 : ℝ)) (𝓝 ((1/3)/(1/24))) :=
    tendsto_const_nhds.div square_limit (by norm_num)
  norm_num at l
  apply l.congr'
  filter_upwards with E
  rw [squareRatio,div_div_eq_mul_div]
  ring

theorem scaled_stabK_limit :
    Tendsto (fun E : ℝ => (1-2*E)^2 * stabK E)
      (𝓝[<] (1/2 : ℝ)) (𝓝 8) := by
  let g (E : ℝ) := (Real.sqrt 8 + 128*(1-2*E))^2
  have c : ContinuousAt g (1/2) := by unfold g; fun_prop
  have l : Tendsto g (𝓝[<] (1/2 : ℝ)) (𝓝 8) := by
    have v : g (1/2) = 8 := by norm_num [g]
    rw [← v]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  apply l.congr'
  filter_upwards [eventually_budget] with E he
  have d : 0 < 1-2*E := by linarith [he.2]
  unfold g stabK
  rw [← mul_pow,mul_add,mul_div_cancel₀ _ d.ne',mul_comm _ (128:ℝ)]

theorem optimalStability_limit (ν : Budget) :
    Tendsto (fun E : ℝ => (1-2*E)^2 * optimalStability ν E)
      (𝓝[<] (1/2 : ℝ)) (𝓝 8) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' scaled_square_limit scaled_stabK_limit
  · filter_upwards [eventually_budget] with E h
    exact mul_le_mul_of_nonneg_left (optimalStability_spec ν h.1 h.2).2.1 (sq_nonneg _)
  · filter_upwards [eventually_budget] with E h
    exact mul_le_mul_of_nonneg_left (optimalStability_spec ν h.1 h.2).2.2 (sq_nonneg _)

/-- Paper 1, Theorem 2. The least constant is taken over the entire
interval and separately in each budget model. -/
theorem theorem2 (ν : Budget) :
    (∀ E : ℝ, 0 ≤ E → E < 1/2 →
      admissibleStability ν E ((Real.sqrt 8 / (1-2*E)+128)^2) ∧
      IsLeast {K : ℝ | admissibleStability ν E K} (optimalStability ν E)) ∧
    Tendsto (fun E : ℝ => (1-2*E)^2 * optimalStability ν E)
      (𝓝[<] (1/2 : ℝ)) (𝓝 8) :=
  ⟨fun _ lo hi => ⟨stability_upper ν hi,(optimalStability_spec ν lo hi).1⟩,
    optimalStability_limit ν⟩

end
end Birrell.Decode
