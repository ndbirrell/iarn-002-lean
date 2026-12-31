module

public import Birrell.AnalyticAllocation
public import Birrell.AnalyticZero

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} {m : Model v} (b : Branch m)

/-- The physical chart is invertible locally. The deficit identity is
valid in a full neighbourhood, so its partial derivatives are physical. -/
def Model.ChartAt (m : Model v) (z : Triple) : Prop :=
  AnalyticAt ℝ m.U z ∧ AnalyticAt ℝ m.D z ∧ AnalyticAt ℝ m.f z ∧
  (∀ᶠ y in 𝓝 z, localCoords v (m.U y) = y ∧
    m.D y = R (critical-y.2.2)-score3 (m.U y)) ∧
  (∀ᶠ p in 𝓝 (m.U z), m.U (localCoords v p) = p)

theorem Branch.chart :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ I, ∀ᶠ q in 𝓝 ((δ,t) : ℝ × ℝ), m.ChartAt (b.z q) := by
  have k := m.au.continuousAt.tendsto
  rw [m.at0] at k
  have h : ∀ᶠ z in 𝓝 (0:Triple), m.ChartAt z := by
    filter_upwards [m.au.eventually_analyticAt,m.ad.eventually_analyticAt,m.af.eventually_analyticAt,
      (m.right.and m.form).eventually_nhds,k.eventually m.left.eventually_nhds] with z a d f u l
    exact ⟨a,d,f,u,l⟩
  apply Branch.uniform (P:=fun p => ∀ᶠ q in 𝓝 p, m.ChartAt (b.z q))
  intro t ht
  have a := (b.z_an ht).continuousAt.tendsto
  rw [b.z0 ht] at a
  exact (a.eventually h).eventually_nhds

/-- Uniform assertions at a signed displacement. K bounds the position
error. M is the common constant in the score estimate. -/
structure Slice (b : Branch m) (K M δ : ℝ) : Prop where
  neighbourhood : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((δ,t) : ℝ × ℝ), b.Regular p ∧ m.ChartAt (b.z p)
  taylor : ∀ t ∈ I, ‖b.g (δ,t) - δ • speed v t‖ ≤ K * δ^2
  free : b.g (δ,0) = (0,0,m.f (0,0,δ)) ∧ b.G (δ,0) = 0
  positive : 0 < δ → ∀ t ∈ I, 0 < (b.g (δ,t)).2.2 ∧
    (t < 1 → 0 < m.f (b.z (δ,t)))
  cubic : 0 < δ → ∀ t ∈ I, |b.G (δ,t)-coeff v t*δ^2| ≤ M*t*δ^3
  optimal : 0 < δ → ∀ γ : ℝ, 0 < γ → Reached v δ γ (b.physical (δ,lam γ)) ∧
    optimizedGap v (critical-δ) γ = b.G (δ,lam γ)
  omitted : v = .mean → 0 < δ → ∀ γ : ℝ, 0 < γ →
    let p := b.physical (δ,lam γ)
    Allocation p δ γ ∧ |excess p - 3*γ*δ/(19*(alpha .mean + 3*γ))| ≤ K * δ^2

theorem Branch.omitted :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ in 𝓝 (0:ℝ), v = .mean → 0 < δ → ∀ γ : ℝ, 0 < γ →
    let p := b.physical (δ,lam γ)
    Allocation p δ γ ∧ |excess p - 3*γ*δ/(19*(alpha .mean + 3*γ))| ≤ K * δ^2 := by
  cases v with
  | cap => exact ⟨1,one_pos,Eventually.of_forall (fun _ h => by cases h)⟩
  | mean =>
    obtain ⟨K,k,h⟩ := b.excess_estimate
    refine ⟨K,k,?_⟩
    filter_upwards [h,b.allocation] with δ a c
    exact fun _ hd γ hg => ⟨c hd γ hg,a hd γ hg⟩

theorem Branch.slice {M : ℝ} (cub : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ∀ t ∈ I,
    |b.G (δ,t)-coeff v t * δ^2| ≤ M*t*δ^3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ in 𝓝 (0:ℝ), Slice b K M δ := by
  obtain ⟨A,ha,a⟩ := b.expansion
  obtain ⟨B,_,d⟩ := b.omitted
  refine ⟨max A B,lt_max_of_lt_left ha,?_⟩
  filter_upwards [b.band,b.chart,a,b.free,b.positive,cub,b.optimal,d]
    with δ r u t f p c o e
  refine ⟨fun x hx => (r x hx).and (u x hx),fun x hx => (t x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),f,
    fun hd x hx => p x hx hd,c,o,?_⟩
  intro hv hd γ hg
  exact ⟨(e hv hd γ hg).1,(e hv hd γ hg).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

/-- Paper 1, Lemma 5, including the estimates for the physical optimizer
and the allocation formula. The radius and the cubic constant are shared
by the two budgets. The position estimates include both penalty limits. -/
theorem lemma5 :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ v : Budget, ∃ (m : Model v) (b : Branch m) (K : ℝ),
      0 < K ∧ (∀ t ∈ I, b.g (0,t) = 0 ∧ b.physical (0,t) = contact ∧
        fderiv ℝ b.g (0,t) (1,0) = speed v t) ∧
      ∀ δ : ℝ, |δ| ≤ r → Slice b K M δ := by
  obtain ⟨M,hM,h⟩ := uniform_cubic
  have a (v : Budget) : ∃ (m : Model v) (b : Branch m) (K : ℝ),
      0 < K ∧ ∀ᶠ δ in 𝓝 (0:ℝ), Slice b K M δ := by
    obtain ⟨u⟩ := hasModel v
    obtain ⟨g⟩ := hasBranch u
    exact ⟨u,g,g.slice (h v u g)⟩
  choose u g K k t using a
  obtain ⟨d,hd,e⟩ := Metric.mem_nhds_iff.mp ((t .mean).and (t .cap))
  refine ⟨d/2,M,by positivity,hM,fun v => ⟨u v,g v,K v,k v,
    fun x hx => ⟨(g v).zero x hx,(g v).physical0 hx,(g v).deriv hx⟩,?_⟩⟩
  intro δ hδ
  have p : δ ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero];linarith
  cases v with
  | mean => exact (e p).1
  | cap => exact (e p).2

end
end Birrell.Decode.LemmaFive
