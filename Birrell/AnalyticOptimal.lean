module

public import Birrell.AnalyticGradient

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} {m : Model v} (b : Branch m)

def lam (γ : ℝ) := γ/(1+γ)

theorem compactify {γ : ℝ} (h : 0 < γ) :
    lam γ ∈ I ∧ lam γ < 1 ∧ γ*(1-lam γ) = lam γ := by
  have t : lam γ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨⟨(div_pos h (by positivity)).le,t.le⟩,t,?_⟩
  unfold lam
  field_simp;ring

theorem Branch.cost {δ t : ℝ} (r : b.Regular (δ,t)) :
    costFor v (b.physical (δ,t)) = critical-δ := by
  have h := congrArg (fun z : Triple => z.2.2) r.2.2.2.2.1
  change critical - costFor v (b.physical (δ,t)) = δ at h
  linarith

theorem Branch.value {δ γ : ℝ} (r : b.Regular (δ,lam γ)) (hg : 0 < γ)
    (pos : 0 < m.f (b.z (δ,lam γ))) :
    profit γ (b.physical (δ,lam γ)) = R (critical-δ)-b.G (δ,lam γ) := by
  let t := lam γ
  let w := (b.g (δ,t)).2.2
  have idf := b.eqn r
  have a : amplitude (b.physical (δ,t)).1 (b.physical (δ,t)).2.1 = m.f (b.z (δ,t)) :=
    (m.amp _).symm
  have e : γ*((1-t)*w)^2 = t*(1-t)*w^2 := by
    linear_combination (1-t)*w^2*(compactify hg).2.2
  rw [profit,penalty3,cyclicLoss,a,max_eq_left pos.le,idf,Branch.G,r.2.2.2.2.2]
  change _ - γ*(((1-t)*w)^2/3) = R (critical-δ) -
    (R (critical-δ)-score3 (b.physical (δ,t)) + t*(1-t)*w^2/3)
  linear_combination -1/3 * e

theorem Branch.stationary :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ∀ γ : ℝ, 0 < γ →
      let p := b.physical (δ,lam γ)
      stationary3 (slope3 v p) (weightFor v p) γ p := by
  have u : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ I,
      DifferentiableAt ℝ m.D (b.z (δ,t)) ∧ DifferentiableAt ℝ m.f (b.z (δ,t)) := by
    apply Branch.uniform (P:=fun q =>
      DifferentiableAt ℝ m.D (b.z q) ∧ DifferentiableAt ℝ m.f (b.z q))
    intro t ht
    have a := (b.z_an ht).continuousAt.tendsto
    rw [b.z0 ht] at a
    filter_upwards [a.eventually m.ad.eventually_analyticAt,a.eventually m.af.eventually_analyticAt]
      with z h k
    exact ⟨h.differentiableAt,k.differentiableAt⟩
  filter_upwards [b.band,b.positive,u,b.small (proportional m),b.small (stationary_of_grad v)]
    with δ r j d e st
  intro hd γ hg
  obtain ⟨ht,l,a⟩ := compactify hg
  have h := (r _ ht).self_of_nhds
  have pos := (j _ ht hd).2 l
  apply st _ ht γ
  apply e _ ht γ
  · rw [h.2.2.2.2.1];exact pos
  rw [h.2.2.2.2.1]
  apply energy_vertical m (q:=((δ,lam γ),b.g (δ,lam γ))) (d _ ht).1 (d _ ht).2 h.2.2.2.1
  change γ*m.f (b.z (δ,lam γ)) = lam γ * (b.g (δ,lam γ)).2.2
  rw [b.eqn h,← mul_assoc,a]

def Reached (v : Budget) (δ γ : ℝ) (p : Triple) : Prop :=
  ∃ c : Choice v (critical-δ),
    fullGram c.z.1 = gram3 p ∧ pureScore c.z.1 c.z.2.1 = score3 p ∧ loss c.z = penalty3 p ∧
    (v = .cap → ∀ i, 1-(J * letters4 c.z.1 i).trace.re = critical-δ) ∧
    IsGreatest (attainable v .three (critical-δ) γ) (c.value γ)

theorem Branch.optimal :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ∀ γ : ℝ, 0 < γ →
      Reached v δ γ (b.physical (δ,lam γ)) ∧
      optimizedGap v (critical-δ) γ = b.G (δ,lam γ) := by
  obtain ⟨N,op,cov,ev⟩ := stationary_support
  obtain ⟨W,w,h⟩ := local_optimum op cov
  let H := fun q : ℝ × ℝ =>
    ((critical-q.1,R (critical-q.1)-b.G q,slope3 v (b.physical q),
      weightFor v (b.physical q)),b.physical q)
  have lim (t : ℝ) (ht : t ∈ I) : Tendsto H (𝓝 (0,t)) (𝓝 (centre,contact)) := by
    have k := (b.regular ht).self_of_nhds
    have p := k.2.1.continuousAt.tendsto
    rw [b.physical0 ht] at p
    have d := k.2.2.1.continuousAt.tendsto
    rw [b.G0 ht] at d
    have a : Tendsto (fun q : ℝ × ℝ => critical-q.1) (𝓝 (0,t)) (𝓝 critical) := by
      simpa using (tendsto_const_nhds (x:=critical)).sub (continuous_fst.tendsto ((0,t) : ℝ × ℝ))
    have cr : Continuous R := by unfold R C S;fun_prop
    have val := ((cr.tendsto critical).comp a).sub d
    rw [sub_zero] at val
    exact (a.prodMk_nhds (val.prodMk_nhds (((slope_limit v).comp p).prodMk_nhds
      ((weight_tends v).comp p)))).prodMk_nhds p
  have reg : ∀ᶠ q : Parameters × Triple in 𝓝 (centre,contact), q.1 ∈ W :=
    (continuous_fst.tendsto (centre,contact)).eventually w
  have localH := Branch.uniform (fun t ht => (lim t ht).eventually (reg.and ev))
  filter_upwards [localH,b.band,b.positive,b.stationary,b.small (realize_cyclic v),
    b.small (frozen_cost v)] with δ wh a j st real fr
  intro hd γ hg
  obtain ⟨ht,lt,_⟩ := compactify hg
  have r := (a _ ht).self_of_nhds
  have c := b.cost r
  let p := b.physical (δ,lam γ)
  obtain ⟨x,q,u,l,k⟩ := real _ ht _ c
  have val : x.value γ = profit γ p := by rw [Choice.value,u,l];rfl
  have eq := val.trans (b.value r hg ((j _ ht hd).2 lt))
  obtain ⟨w1,w2⟩ := wh _ ht
  have rel : H (δ,lam γ) =
      ((critical-δ,x.value γ,slope3 v p,weightFor v p),p) := by rw [eq]
  rw [rel] at w1 w2
  have obj : objective3 (slope3 v p) (weightFor v p) γ p =
      slope3 v p*(critical-δ)-x.value γ := by
    change slope3 v p*tailCost (weightedH (weightFor v p) (gram3 p))-score3 p+γ*penalty3 p=_
    rw [(fr _ ht).1.self_of_nhds,← show costFor v p = wtCost p (weightFor v p) from rfl,
      show costFor v p = critical-δ from c,val,profit]
    ring
  have hv : v=.mean → weightFor v p=0 := by intro e;subst v;rfl
  obtain ⟨best,z⟩ := h v (critical-δ) γ _ _ x hg w1 hv (w2 γ hg.le (st hd γ hg) obj.ge)
  exact ⟨⟨x,q,u,l,k,best⟩,by rw [optimizedGap,z,eq];ring⟩

end
end Birrell.Decode.LemmaFive
