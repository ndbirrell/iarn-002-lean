module

public import Birrell.CubicPair

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-- Fit the optimizing branch and the comparison point into the same
neighbourhood and budget. The common interval depends on the requested
neighbourhood, never on the penalty. -/
theorem branch_with_errors (v : Budget) {M : ℝ} (hm : 0 < M)
    (reg : ∀ᶠ p in 𝓝 contact, ComparisonRegion v M p)
    (W : Set (Parameters × Triple)) (hW : W ∈ 𝓝 (centre,contact)) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ γ : ℝ, 0 < δ → 0 < γ →
      ∃ (s τ : ℝ) (p : Triple) (c : Choice v (critical-δ)),
        ((critical-δ,c.value γ,s,τ),p) ∈ W ∧ (v = .mean → τ=0) ∧
        stationary3 s τ γ p ∧ objective3 s τ γ p=s*(critical-δ)-c.value γ ∧
        nearForm v δ γ (M*δ) (R (critical-δ)-c.value γ) := by
  obtain ⟨N,op,cov,ev⟩ := stationary_support
  obtain ⟨Z,hZ,transfer⟩ := local_optimum op cov
  obtain ⟨η,hη,lift⟩ := comparison_lift v reg
  have e : ∀ᶠ z : Parameters × Triple in 𝓝 (centre,contact),
      z ∈ W ∧ z.1 ∈ Z ∧ ComparisonRegion v M z.2 :=
    (show ∀ᶠ z in 𝓝 (centre,contact), z ∈ W from hW).and
      (((continuous_fst.tendsto (centre,contact)).eventually
        (show ∀ᶠ z in 𝓝 centre, z ∈ Z from hZ)).and ((continuous_snd.tendsto _).eventually reg))
  have t : Tendsto (fun δ : ℝ => critical-δ) (𝓝 0) (𝓝 critical) := by
    have d : Continuous (fun δ : ℝ => critical-δ) := by fun_prop
    simpa only [sub_zero] using d.tendsto 0
  filter_upwards [t.eventually (nearby_stationary v _ (e.and ev)),
    Iio_mem_nhds hη,Iio_mem_nhds (show (0:ℝ)<1/216 by norm_num),Iio_mem_nhds critical_range.1,
    Iio_mem_nhds (show 0 < 1/M by positivity)] with δ h hu hs he hM
  intro γ hd hg
  obtain ⟨p,c,⟨⟨w,z,r⟩,support⟩,q,m,g,eq⟩ := h γ hg
  have wt : v=.mean → weightFor v p=0 := by intro hv;subst v;rfl
  have opt := (transfer v _ γ _ _ c hg z wt (support γ hg.le g eq.ge)).1
  have md : M*δ ≤ 1 := by
    rw [mul_comm]; exact ((lt_div_iff₀ hm).mp hM).le
  exact ⟨_,_,p,c,w,wt,g,eq,comparison_pair hd hs he hg hm md r q m opt (lift δ hd hu)⟩

/-- All hypotheses of the earlier local-to-global transfer hold in the
physical game, with one remainder constant for both budgets. -/
theorem stationary_data : ∃ M : ℝ, 0 < M ∧ stationaryData M := by
  obtain ⟨M,hM,h⟩ := common_comparison
  refine ⟨M,hM,?_⟩
  intro W hW
  have a := branch_with_errors .mean hM (h .mean) W hW
  have b := branch_with_errors .cap hM (h .cap) W hW
  obtain ⟨η,hη,u⟩ := Metric.mem_nhds_iff.mp (a.and b)
  refine ⟨η,hη,?_⟩
  intro v δ γ hd hu hg
  have e : δ ∈ Metric.ball (0:ℝ) η := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
  cases v with
  | mean => exact (u e).1 γ hd hg
  | cap => exact (u e).2 γ hd hg

/-- Paper 1, Theorem 3, sharp expansion and exact attainment.
The same constants work for both constraints, with all finite positive
penalties quantified after the constants. -/
theorem theorem3_uniform :
    ∃ δ₀ M : ℝ, 0 < δ₀ ∧ 0 ≤ M ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      |optimizedGap v (critical-δ) γ - gapCoeff v γ * δ^2| ≤ M*(γ/(1+γ))*δ^3 ∧
      ∃ c : Choice v (critical-δ), IsGreatest (attainable v .three (critical-δ) γ) (c.value γ) := by
  obtain ⟨B,hB,h⟩ := stationary_data
  exact sharp_of_stationary hB.le h

end
end Birrell.Decode
