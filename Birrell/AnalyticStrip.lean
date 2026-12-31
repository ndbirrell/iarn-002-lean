module

public import Birrell.AnalyticIF

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

local notation "Par" => ℝ × ℝ
local notation "Tot" => (ℝ × ℝ) × Triple

/-- Invert the map which keeps the parameters and replaces the three
unknowns by the residuals. A trivial vertical kernel suffices. -/
theorem invert_system (F : Tot → Triple) (a : Par)
    (ha : AnalyticAt ℝ F (a,0)) (hz : F (a,0) = 0)
    (hinj : ∀ z : Triple, fderiv ℝ F (a,0) (0,z) = 0 → z = 0) :
    ∃ R : Tot → Tot, AnalyticAt ℝ R (a,0) ∧
      (∀ᶠ y in 𝓝 ((a,0) : Tot), ((R y).1,F (R y)) = y) ∧
      (∀ᶠ x in 𝓝 ((a,0) : Tot), R (x.1,F x) = x) := by
  let H : Tot → Tot := fun x => (x.1, F x)
  have h : AnalyticAt ℝ H (a,0) := analyticAt_fst.prod ha
  let L := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Triple).prod (fderiv ℝ F (a,0))
  have d : HasStrictFDerivAt H L (a,0) :=
    hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have ker (x : Tot) (hx : L x = 0) : x = 0 := by
    obtain ⟨p,z⟩ := x
    have e : p = 0 := congrArg Prod.fst hx
    subst p
    exact Prod.ext rfl (hinj z (congrArg Prod.snd hx))
  have inj : Function.Injective L := by
    intro x y e
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))
  have sur : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap) inj
  let A : Tot ≃L[ℝ] Tot :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have g := analytic_inverse (A := A) h d
  have e : H (a,0) = (a,0) := Prod.ext rfl hz
  rw [e] at g
  exact g

/-- Select a minimum-norm root whenever one exists. Only values near
contact are used, where the minimum is attained uniquely. -/
private def minRoot (F : Tot → Triple) (p : Par) : Triple := by
  classical
  exact if h : ∃ z : Triple, F (p,z) = 0 ∧ ∀ w : Triple, F (p,w) = 0 → ‖z‖ ≤ ‖w‖ then
    h.choose else 0

private theorem minRoot_eq {F : Tot → Triple} {p : Par} {z : Triple}
    (hz : F (p,z) = 0) (hu : ∀ w : Triple, F (p,w) = 0 → ‖w‖ ≤ ‖z‖ → w = z) :
    minRoot F p = z := by
  have h : ∃ y : Triple, F (p,y) = 0 ∧ ∀ w : Triple, F (p,w) = 0 → ‖y‖ ≤ ‖w‖ := by
    refine ⟨z,hz,fun w hw => ?_⟩
    rcases le_total ‖z‖ ‖w‖ with k|k
    · exact k
    · exact (congrArg (fun u : Triple => ‖u‖) (hu w hw k).symm).le
  rw [minRoot,dite_eq_left h]
  exact hu _ h.choose_spec.1 (h.choose_spec.2 z hz)

private theorem local_solution (F : Tot → Triple) (a : Par)
    (ha : AnalyticAt ℝ F (a,0)) (hz : F (a,0) = 0)
    (hinj : ∀ z : Triple, fderiv ℝ F (a,0) (0,z) = 0 → z = 0) :
    ∀ᶠ p in 𝓝 a, AnalyticAt ℝ (minRoot F) p ∧ F (p, minRoot F p) = 0 := by
  obtain ⟨R,ar,hr,hl⟩ := invert_system F a ha hz hinj
  let i : Par → Tot := fun p => (p,0)
  have ai : AnalyticAt ℝ i a := analyticAt_id.prod analyticAt_const
  have ak : AnalyticAt ℝ (R ∘ i) a := ar.comp (f := i) ai
  let k : Par → Triple := fun p => (R (i p)).2
  have an : AnalyticAt ℝ k a := analyticAt_snd.comp ak
  have h0 : k a = 0 := by
    have l : R (a,F (a,0)) = (a,0) := hl.self_of_nhds
    rw [hz] at l
    exact congrArg Prod.snd l
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hl
  have t : Tendsto k (𝓝 a) (𝓝 0) := h0 ▸ an.continuousAt.tendsto
  have u : ∀ᶠ p in 𝓝 a, minRoot F p = k p ∧ F (p,k p) = 0 := by
    filter_upwards [ai.continuousAt.tendsto.eventually hr,Metric.ball_mem_nhds a hε,
      t.eventually (Metric.ball_mem_nhds 0 hε)] with p e hp hk
    have hp1 : (R (i p)).1 = p := congrArg Prod.fst e
    have q : R (i p) = (p,k p) := Prod.ext hp1 rfl
    have r : F (R (i p)) = 0 := congrArg Prod.snd e
    rw [q] at r
    refine ⟨minRoot_eq r ?_,r⟩
    intro w hw le
    have b : (p,w) ∈ Metric.ball ((a,0) : Tot) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hp (by
        change dist w 0 < ε
        rw [dist_zero_right]
        exact lt_of_le_of_lt le (by simpa [Metric.mem_ball] using hk))
    have d : R (p,F (p,w)) = (p,w) := hball b
    rw [hw] at d
    exact congrArg Prod.snd d.symm
  have eq : k =ᶠ[𝓝 a] minRoot F := u.mono fun _ h => h.1.symm
  filter_upwards [u,eq.eventually_nhds,an.eventually_analyticAt] with p hp he ha'
  exact ⟨ha'.congr he,by rw [hp.1,hp.2]⟩

/-- A single analytic germ along the entire segment of penalties.
Local implicit solutions agree with a common choice by uniqueness in
a ball around the zero root, so no selection of overlapping charts is needed. -/
theorem analytic_strip (F : (ℝ × ℝ) × Triple → Triple)
    (ha : ∀ t ∈ Set.Icc (0:ℝ) 1, AnalyticAt ℝ F ((0,t),0))
    (hz : ∀ t : ℝ, F ((0,t),0) = 0)
    (hinj : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z : Triple,
      fderiv ℝ F ((0,t),0) (0,z) = 0 → z = 0) :
    ∃ g : ℝ × ℝ → Triple, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), AnalyticAt ℝ g p ∧ F (p, g p) = 0) ∧
      g (0,t) = 0 := by
  refine ⟨minRoot F, fun t ht => ⟨local_solution F _ (ha t ht) (hz t) (hinj t ht), ?_⟩⟩
  apply minRoot_eq (hz t)
  intro w _ h
  rw [norm_zero] at h
  exact norm_le_zero_iff.mp h

end
end Birrell.Decode
