module

public import Birrell.BrRadial
public import Birrell.BrMinimum

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem stationary_max (v : Budget) : ∀ᶠ p in 𝓝 contact, ∀ γ,
    IsLocalMaxOn (profit γ) {x | costFor v x = costFor v p} p →
    stationary3 (slope3 v p) (weightFor v p) γ p := by
  filter_upwards [(cost_smooth v).eventually (by norm_num),
    score_smooth.eventually (by norm_num),loss_smooth.eventually (by norm_num),
    (radial_cont v).eventually_ne (radial_nz v),frozen_cost v] with p u b l nz f
  intro γ m
  have g := critical_gradient nz u b l m
  have n : ContDiffAt ℝ 1 (profit γ) p := (b.of_le (by norm_num)).sub (contDiffAt_const.mul l)
  have d := (f.2.const_mul (slope3 v p)).sub (n.differentiableAt (by norm_num)).hasFDerivAt
  rw [g,sub_self] at d
  have h : HasFDerivAt (objective3 (slope3 v p) (weightFor v p) γ) (0 : Triple →L[ℝ] ℝ) p := by
    apply d.congr_of_eventuallyEq
    filter_upwards [f.1] with q hq
    change slope3 v p * tailCost (weightedH (weightFor v p) (gram3 q)) - score3 q +
      γ*penalty3 q = slope3 v p*wtCost q (weightFor v p) - (score3 q-γ*penalty3 q)
    rw [hq];ring
  intro q
  have w : HasDerivAt (fun t : ℝ => (1-t) • p + t • q) (q-p) 0 := by
    exact ((((hasDerivAt_id' (0:ℝ)).const_sub 1).smul_const p).add
      ((hasDerivAt_id' (0:ℝ)).smul_const q)) |>.congr_deriv (show (-1:ℝ) • p + (1:ℝ) • q=q-p by module)
  exact h.comp_hasDerivAt_of_eq 0 w (by simp)

set_option maxHeartbeats 750000 in
theorem nearby_stationary (v : Budget) :
    ∀ W ∈ 𝓝 (centre,contact), ∀ᶠ e in 𝓝 critical, ∀ γ : ℝ, 0 < γ →
     ∃ (p : Triple) (c : Choice v e),
      ((e,c.value γ,slope3 v p,weightFor v p),p) ∈ W ∧ costFor v p=e ∧
      c.value γ = profit γ p ∧ stationary3 (slope3 v p) (weightFor v p) γ p ∧
      objective3 (slope3 v p) (weightFor v p) γ p = slope3 v p*e-c.value γ := by
  intro W hW
  have t : Tendsto (fun z : Triple × ℝ => ((costFor v z.1,z.2,slope3 v z.1,weightFor v z.1),z.1))
      (𝓝 (contact,score3 contact)) (𝓝 (centre,contact)) := by
    have a := (continuous_fst.tendsto (contact,score3 contact))
    have b := continuous_snd.tendsto (contact,score3 contact)
    have u := (cost_smooth v).continuousAt.tendsto.comp a
    change Tendsto (fun z : Triple × ℝ => costFor v z.1) _ (𝓝 (costFor v contact)) at u
    rw [cost_contact] at u
    have h := (u.prodMk_nhds (b.prodMk_nhds (((slope_limit v).comp a).prodMk_nhds
      ((weight_tends v).comp a)))).prodMk_nhds a
    simpa only [Function.comp_def,centre,score_contact] using h
  obtain ⟨U,hU,V,hV,place⟩ := mem_nhds_prod_iff.mp (t hW)
  have con : ∀ᶠ p in 𝓝 contact, ContinuousAt (costFor v) p ∧ ContinuousAt score3 p ∧
      ContinuousAt penalty3 p := by
    filter_upwards [(cost_smooth v).eventually (by norm_num),score_smooth.eventually (by norm_num),
      loss_smooth.eventually (by norm_num)] with p c s l
    exact ⟨c.continuousAt,s.continuousAt,l.continuousAt⟩
  have zone := (show ∀ᶠ p in 𝓝 contact, p ∈ U from hU).and ((stationary_max v).and
    ((cyclic_value v).and (frozen_cost v)))
  have z := near_minimum con (cost_strict v) (by intro p; unfold penalty3 cyclicLoss;positivity)
    (zero_anchor v) _ zone V hV
  rw [cost_contact] at z
  filter_upwards [z] with e he
  intro γ hg
  obtain ⟨p,⟨a,m,c,f⟩,pe,b,l⟩ := he γ hg
  obtain ⟨x,hx⟩ := c e pe
  have val : x.value γ=profit γ p := hx γ
  refine ⟨p,x,?_,pe,val,m γ l,?_⟩
  · rw [val]
    have j : ((costFor v p,profit γ p,slope3 v p,weightFor v p),p) ∈ W :=
      @place (p,profit γ p) ⟨a,b⟩
    rw [pe] at j
    exact j
  · change slope3 v p*tailCost (weightedH (weightFor v p) (gram3 p))-score3 p+γ*penalty3 p=_
    rw [f.1.self_of_nhds,← show costFor v p = wtCost p (weightFor v p) from rfl,pe,hx]
    ring

theorem optimal_branch (v : Budget) (U : Set Triple) (hU : U ∈ 𝓝 contact) :
    ∀ᶠ e in 𝓝 critical, ∀ γ : ℝ, 0 < γ →
     ∃ (p : Triple) (c : Choice v e), p ∈ U ∧ costFor v p=e ∧
      c.value γ=profit γ p ∧ stationary3 (slope3 v p) (weightFor v p) γ p ∧
      IsGreatest (attainable v .three e γ) (c.value γ) ∧
      optimizedGap v e γ = R e - profit γ p := by
  obtain ⟨N,op,cov,ev⟩ := stationary_support
  obtain ⟨W,w,h⟩ := local_optimum op cov
  have r : ∀ᶠ z : Parameters × Triple in 𝓝 (centre,contact), z.1 ∈ W ∧ z.2 ∈ U :=
    ((continuous_fst.tendsto (centre,contact)).eventually (show ∀ᶠ z in 𝓝 centre,z ∈ W from w)).and
      ((continuous_snd.tendsto (centre,contact)).eventually (show ∀ᶠ z in 𝓝 contact,z ∈ U from hU))
  filter_upwards [nearby_stationary v _ (r.and ev)] with e he
  intro γ hg
  obtain ⟨p,c,⟨⟨wc,pu⟩,l⟩,q,m,t,eq⟩ := he γ hg
  have hv : v=.mean → weightFor v p=0 := by intro a;subst v;rfl
  obtain ⟨a,b⟩ := h v e γ _ _ c hg wc hv (l γ hg.le t eq.ge)
  exact ⟨p,c,pu,q,m,t,a,by rw [optimizedGap,b,m]⟩

/-- Theorem 3, cyclic optimality. A single radius works simultaneously
for both budgets and all finite positive penalties. -/
theorem theorem3_cyclic :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      ∃ c : Choice v (critical-δ), IsGreatest (attainable v .three (critical-δ) γ) (c.value γ) := by
  have h := (optimal_branch .mean _ univ_mem).and (optimal_branch .cap _ univ_mem)
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨d,hd,?_⟩
  intro v δ γ hδ hu hg
  have e : critical-δ ∈ Metric.ball critical d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hδ]
    exact hu
  cases v with
  | mean =>
    obtain ⟨_,c,_,_,_,_,g,_⟩ := (hb e).1 γ hg
    exact ⟨c,g⟩
  | cap =>
    obtain ⟨_,c,_,_,_,_,g,_⟩ := (hb e).2 γ hg
    exact ⟨c,g⟩

end
end Birrell.Decode
