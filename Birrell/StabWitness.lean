module

public import Birrell.StabModel
public import Birrell.StabSquare

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

/-- Every letter of the square meets the budget with equality. Its spectral
draw is deterministic so the error is unchanged by refinement. -/
theorem square_seed (ν : Budget) {e : ℝ} (lo : 0 ≤ e) (hi : e < 1/2) (i : Fin 3) :
    refinedSeed ν 1 e e (squareVector e i) ((1-2*e)^2/3) := by
  obtain ⟨A,P,O,a,p,r,o,t,y,z⟩ := square_frame lo hi i
  obtain ⟨s,d⟩ := SpectralDraw.pure_draw a
  refine ⟨4,1,letters4 A,P,O,s,fun _ => (1-2*e)^2/3,
    fun j => (letters4_pure (diag_weighted.mp a) j).1,p,r,o,
    fun _ j => (t j).le,fun x => by rw [d x]; exact z,?_,y.symm,?_⟩
  · rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp [Fin.sum_univ_four]
    linarith [t 0,t 1,t 2,t 3]
  · rw [← Finset.sum_mul,s.weight_total,one_mul]

theorem square_saturates {e : ℝ} (lo : 0 ≤ e) (hi : e < 1/2) :
    ∑ j, (squareVector e 0 j)^2 = S e := by
  have a : 0 ≤ 1-(1-2*e)^2 := by nlinarith
  have b : 0 ≤ 1-(1-2*e)^2/2 := by linarith
  norm_num [Fin.sum_univ_three,squareVector,Real.sq_sqrt a,Real.sq_sqrt b,S]
  ring

/-- Even at one budget the squared-bias deficit cannot control N. -/
theorem squared_bias_obstruction (ν : Budget) {e : ℝ} (lo : 0 ≤ e)
    (hi : e < 1/2) (K : ℝ) :
    ∃ v u, refinedLaw ν 1 e v u ∧ K * (S e - ∑ j, (v j)^2) < u := by
  refine ⟨_,_,(square_seed ν lo hi 0).single le_rfl,?_⟩
  rw [square_saturates lo hi,sub_self,mul_zero]
  have hd : 0 < 1-2*e := by linarith
  positivity

end
end Birrell.Decode
