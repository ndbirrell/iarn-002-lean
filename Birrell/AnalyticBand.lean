module

public import Birrell.AnalyticSolution
public import Birrell.AnalyticModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} {m : Model v} (b : Branch m)

def Branch.z (p : ℝ × ℝ) : Triple := point (p,b.g p)
def Branch.physical (p : ℝ × ℝ) := m.U (b.z p)
def Branch.G (p : ℝ × ℝ) := m.D (b.z p) + p.2 * (1-p.2) * (b.g p).2.2 ^ 2 / 3

theorem Branch.z0 {t : ℝ} (ht : t ∈ I) : b.z (0,t) = 0 := by
  simp [Branch.z,point,b.zero t ht]
theorem Branch.physical0 {t : ℝ} (ht : t ∈ I) : b.physical (0,t) = contact := by
  rw [Branch.physical,b.z0 ht,m.at0]
theorem Branch.G0 {t : ℝ} (ht : t ∈ I) : b.G (0,t) = 0 := by
  rw [Branch.G,b.z0 ht,b.zero t ht]
  simp [Model.D,piece]

/-- All equations hold on a neighbourhood of each point of the strip,
including the two limiting values of the compactified penalty. -/
def Branch.Regular (p : ℝ × ℝ) : Prop :=
  AnalyticAt ℝ b.g p ∧ AnalyticAt ℝ b.physical p ∧ AnalyticAt ℝ b.G p ∧
  system m (p,b.g p) = 0 ∧ localCoords v (b.physical p) = b.z p ∧
  m.D (b.z p) = R (critical-p.1)-score3 (b.physical p)

theorem Branch.z_an {t : ℝ} (ht : t ∈ I) : AnalyticAt ℝ b.z (0,t) := by
  have a : ContDiffAt ℝ ω b.g (0,t) := (b.an ht).contDiffAt
  apply ContDiffAt.analyticAt
  unfold Branch.z point
  fun_prop

theorem Branch.regular {t : ℝ} (ht : t ∈ I) :
    ∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), b.Regular p := by
  have z := b.z_an ht
  have a : AnalyticAt ℝ b.physical (0,t) :=
    (show AnalyticAt ℝ m.U (b.z (0,t)) by rw [b.z0 ht]; exact m.au).comp z
  have d : ContDiffAt ℝ ω (fun p => m.D (b.z p)) (0,t) :=
    ((show AnalyticAt ℝ m.D (b.z (0,t)) by rw [b.z0 ht]; exact m.ad).comp z).contDiffAt
  have u : ContDiffAt ℝ ω b.g (0,t) := (b.an ht).contDiffAt
  have f : AnalyticAt ℝ b.G (0,t) := by
    apply ContDiffAt.analyticAt
    unfold Branch.G
    fun_prop
  have h := z.continuousAt.tendsto
  rw [b.z0 ht] at h
  filter_upwards [b.near t ht,a.eventually_analyticAt,f.eventually_analyticAt,
    h.eventually m.right,h.eventually m.form] with p r x y i j
  exact ⟨r.1,x,y,r.2,i,j⟩

theorem Branch.uniform {P : (ℝ × ℝ) → Prop}
    (h : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), P p) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ I, P (δ,t) :=
  isCompact_Icc.eventually_forall_of_forall_eventually (P:=fun d t => P (d,t)) h

theorem Branch.band :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ I, ∀ᶠ p in 𝓝 ((δ,t) : ℝ × ℝ), b.Regular p :=
  Branch.uniform (P:=fun q => ∀ᶠ p in 𝓝 q, b.Regular p)
    (fun _ ht => (b.regular ht).eventually_nhds)

theorem Branch.small {P : Triple → Prop} (h : ∀ᶠ z in 𝓝 contact, P z) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ I, P (b.physical (δ,t)) := by
  apply Branch.uniform (P:=fun q => P (b.physical q))
  intro t ht
  have a := (b.regular ht).self_of_nhds.2.1.continuousAt.tendsto
  rw [b.physical0 ht] at a
  exact a.eventually h

theorem Branch.eqn {p : ℝ × ℝ} (r : b.Regular p) :
    m.f (b.z p) = (1-p.2)*(b.g p).2.2 := by
  have h := congrArg (fun q : Triple => q.2.2) r.2.2.2.1
  exact sub_eq_zero.mp h

theorem Branch.positive :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ I, 0 < δ →
      0 < (b.g (δ,t)).2.2 ∧ (t < 1 → 0 < m.f (b.z (δ,t))) := by
  obtain ⟨K,hK,a⟩ := b.expansion
  have ha := alpha_pos v
  have hk := kappa_pos
  let c := 3*kappa*alpha v/(alpha v+3)
  have hc : 0 < c := by unfold c;positivity
  filter_upwards [a,b.band,Iio_mem_nhds (div_pos hc hK)] with δ u r i
  intro t ht hd
  have j := (norm_snd_le (b.g (δ,t) - δ • speed v t).2).trans
    ((norm_snd_le _).trans (u t ht))
  change |(b.g (δ,t)).2.2 - δ * speedW v t| ≤ K*δ^2 at j
  have l : c ≤ speedW v t := by
    apply div_le_div_of_nonneg_left (by positivity) (den_pos v ht)
    unfold den
    nlinarith [ht.1,ht.2]
  have w : 0 < (b.g (δ,t)).2.2 := by
    have k : δ*K<c := (lt_div_iff₀ hK).mp i
    linarith only [(abs_le.mp j).1,mul_lt_mul_of_pos_left (k.trans_le l) hd]
  refine ⟨w,fun lt => ?_⟩
  rw [b.eqn (r t ht).self_of_nhds]
  exact mul_pos (sub_pos.mpr lt) w

end
end Birrell.Decode.LemmaFive
