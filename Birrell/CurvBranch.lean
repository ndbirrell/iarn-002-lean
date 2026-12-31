module

public import Birrell.CurvSupport

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

/-- Remaining input on the cyclic branch, with a single remainder
constant and a single interval for both budgets and all penalties.
The value equation and the first variation are pointwise conditions.
There is no comparison with other preparations in this predicate. -/
def stationaryData (B : ℝ) : Prop :=
  ∀ W ∈ 𝓝 (centre,contact), ∃ η : ℝ, 0 < η ∧
    ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < η → 0 < γ →
    ∃ (s τ : ℝ) (p : Triple) (c : Choice v (critical-δ)),
      ((critical-δ,c.value γ,s,τ),p) ∈ W ∧ (v = .mean → τ=0) ∧
      stationary3 s τ γ p ∧
      objective3 s τ γ p = s*(critical-δ)-c.value γ ∧
      nearForm v δ γ (B*δ) (R (critical-δ)-c.value γ)

theorem sharp_of_stationary {B : ℝ} (nn : 0 ≤ B) (branch : stationaryData B) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 0 ≤ K ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      |optimizedGap v (critical-δ) γ - gapCoeff v γ * δ^2| ≤ K*(γ/(1+γ))*δ^3 ∧
      ∃ c : Choice v (critical-δ), IsGreatest (attainable v .three (critical-δ) γ) (c.value γ) := by
  obtain ⟨N,op,cov,ev⟩ := stationary_support
  apply sharp_of_local op cov nn
  intro W hW
  have h : ∀ᶠ w : Parameters × Triple in 𝓝 (centre,contact), w.1 ∈ W :=
    (continuous_fst.tendsto (centre,contact)).eventually hW
  obtain ⟨η,hη,hb⟩ := branch _ (h.and ev)
  refine ⟨η,hη,?_⟩
  intro v δ γ hd hu hg
  obtain ⟨s,τ,p,c,⟨mem,supp⟩,mean,st,eq,form⟩ := hb v δ γ hd hu hg
  exact ⟨s,τ,c,mem,mean,supp γ hg.le st eq.ge,form⟩

end
end Birrell.Decode
