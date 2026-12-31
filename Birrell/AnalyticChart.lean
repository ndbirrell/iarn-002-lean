module

public import Birrell.AnalyticChartCost
public import Birrell.AnalyticChartBias

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
open scoped ContDiff
noncomputable section

private theorem mean_analytic (x y : ℝ) :
    ContDiffAt ℝ ω (fun p => meanNumer p x y / meanDen p) contact := by
  have a := rad_analytic
  have b := biasP_analytic
  have c := scoreBound_analytic .mean
  have j : ContDiffAt ℝ ω mid3 contact := by unfold mid3;fun_prop
  have h : ContDiffAt ℝ ω off3 contact := by unfold off3;fun_prop
  have t : ContDiffAt ℝ ω biasC contact := by unfold biasC;fun_prop
  have f : ContDiffAt ℝ ω pairFactor contact := by unfold pairFactor aPair;fun_prop
  have n : ContDiffAt ℝ ω (fun p => meanNumer p x y) contact := by
    unfold meanNumer kFirst
    fun_prop (disch := (rw [P_at_contact];positivity))
  exact n.div (show ContDiffAt ℝ ω meanDen contact by unfold meanDen;fun_prop)
    (by rw [meanDen_at_contact.1];positivity)

/-- All the coefficients of the exact quadratic deficit representation
are analytic on a neighbourhood of contact in each budget model. -/
theorem form_analytic (v : Budget) (x y : ℝ) :
    AnalyticAt ℝ (fun p => deficitForm v p x y) contact := by
  apply ContDiffAt.analyticAt
  cases v
  · exact (mean_analytic x y).add contDiffAt_const
  · have s := capMultiplier_analytic
    have r := rad_analytic
    exact (mean_analytic x y).add
      (show ContDiffAt ℝ ω (fun p : Triple =>
        capMultiplier p*(2*(1+p.1)*x+6*rad3 p*y)^2) contact by fun_prop)

end
end Birrell.Decode
