module

public import Birrell.StabSharp
public import Birrell.StabDistance

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

/-- Least constant for the alternative Euclidean deficit. -/
def optimalDistance (ν : Budget) (E : ℝ) := bestWith ν biasDistance E

theorem optimalDistance_spec (ν : Budget) {E : ℝ} (lo : 0 ≤ E) (hi : E < 1/2) :
    IsLeast {K : ℝ | validWith ν biasDistance E K} (optimalDistance ν E) ∧
    squareRatio E * (2*C E*Real.sqrt 3) ≤ optimalDistance ν E ∧
    optimalDistance ν E ≤ stabK E * (2*Real.sqrt 3) := by
  obtain ⟨p,r⟩ := symmetric_distance lo hi
  have l := bestWith_spec lo (distance_upper ν hi) (symmetric_square ν lo hi) p
  refine ⟨l.1,?_,l.2.2⟩
  apply le_trans _ l.2.1
  apply (le_div_iff₀ p).mpr
  rw [mul_assoc,r,squareRatio,div_mul_cancel₀ _ (square_deficit_pos lo hi).ne']

/-- With the norm of the bias deviation as deficit, the sharp scaled
constant is 16√3. The lower bound uses shared randomness. -/
theorem optimalDistance_limit (ν : Budget) :
    Tendsto (fun E : ℝ => (1-2*E)^2 * optimalDistance ν E)
      (𝓝[<] (1/2 : ℝ)) (𝓝 (16*Real.sqrt 3)) := by
  let g (E : ℝ) := 2*C E*Real.sqrt 3
  have cg : ContinuousAt g (1/2) := by unfold g C S; fun_prop
  have a : Tendsto g (𝓝[<] (1/2 : ℝ)) (𝓝 (2*Real.sqrt 3)) := by
    have w : g (1/2) = 2*Real.sqrt 3 := by norm_num [g,C,S]
    rw [← w]
    exact cg.tendsto.mono_left nhdsWithin_le_nhds
  have b : Tendsto (fun _ : ℝ => 2*Real.sqrt 3) (𝓝[<] (1/2 : ℝ))
      (𝓝 (2*Real.sqrt 3)) := tendsto_const_nhds
  rw [show 16*Real.sqrt 3 = 8*(2*Real.sqrt 3) by ring]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaled_square_limit.mul a)
    (scaled_stabK_limit.mul b)
  · filter_upwards [eventually_budget] with E h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (optimalDistance_spec ν h.1 h.2).2.1 (sq_nonneg _)
  · filter_upwards [eventually_budget] with E h
    rw [mul_assoc ((1-2*E)^2) (stabK E)]
    exact mul_le_mul_of_nonneg_left (optimalDistance_spec ν h.1 h.2).2.2 (sq_nonneg _)

end
end Birrell.Decode
