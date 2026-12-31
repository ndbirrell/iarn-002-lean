module

public import Birrell.CurvBranch

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology Metric
noncomputable section

/-- A zero-loss reference point on each nearby level set controls
penalized maximizers uniformly for arbitrarily large penalties. -/
theorem near_minimum {u b l : Triple → ℝ} {c : Triple} {s : ℝ}
    (cont : ∀ᶠ p in 𝓝 c, ContinuousAt u p ∧ ContinuousAt b p ∧ ContinuousAt l p)
    (strict : ∀ᶠ p in 𝓝 c, p ≠ c → s*u c - b c < s*u p - b p)
    (nn : ∀ p, 0 ≤ l p)
    (anchor : ∀ U ∈ 𝓝 c, ∀ᶠ e in 𝓝 (u c), ∃ p ∈ U, u p=e ∧ l p=0) :
    ∀ U ∈ 𝓝 c, ∀ V ∈ 𝓝 (b c), ∀ᶠ e in 𝓝 (u c), ∀ γ : ℝ, 0 < γ →
      ∃ p ∈ U, u p=e ∧ b p-γ*l p ∈ V ∧
        IsLocalMaxOn (fun x => b x-γ*l x) {x | u x = u p} p := by
  intro U hU V hV
  obtain ⟨ε,hε,inside⟩ := Metric.mem_nhds_iff.mp hV
  have h : ∀ᶠ p in 𝓝 c, p ∈ U ∧ dist (b p) (b c) < ε :=
    (show ∀ᶠ p in 𝓝 c, p ∈ U from hU).and (cont.self_of_nhds.2.1.eventually (ball_mem_nhds _ hε))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (h.and (cont.and strict))
  let K := closedBall c r
  let F := fun p => s*u p - b p
  have hu : ContinuousOn u K := fun x hx => (hs hx).2.1.1.continuousWithinAt
  have hb : ContinuousOn b K := fun x hx => (hs hx).2.1.2.1.continuousWithinAt
  have hl : ContinuousOn l K := fun x hx => (hs hx).2.1.2.2.continuousWithinAt
  have hf : ContinuousOn F K := (continuousOn_const.mul hu).sub hb
  have hc : ∃ a : ℝ, F c < a ∧ ∀ p ∈ K, F p < a → p ∈ ball c r := by
    by_cases hn : (sphere c r).Nonempty
    · obtain ⟨x,hx,hmin⟩ := (isCompact_sphere c r).exists_isMinOn hn
        (hf.mono sphere_subset_closedBall)
      have ne : x ≠ c := by
        intro he
        rw [mem_sphere,he,dist_self] at hx
        exact hr.ne hx
      refine ⟨F x,(hs (sphere_subset_closedBall hx)).2.2 ne,?_⟩
      intro p hp hp'
      exact lt_of_le_of_ne (mem_closedBall.mp hp) fun eq =>
        hp'.not_ge (hmin (show p ∈ sphere c r from eq))
    · refine ⟨F c+1,by linarith,?_⟩
      intro p hp _
      exact lt_of_le_of_ne (mem_closedBall.mp hp) fun eq => hn ⟨p,eq⟩
  obtain ⟨a,ha,hint⟩ := hc
  have hk : K ∈ 𝓝 c := closedBall_mem_nhds _ hr
  have hf' : ContinuousAt F c := hf.continuousAt hk
  have ref := anchor (K ∩ F ⁻¹' Set.Iio a) (inter_mem hk (hf' (Iio_mem_nhds ha)))
  filter_upwards [ref] with e he
  intro γ hγ
  obtain ⟨p,⟨hp,hpa⟩,hpe,hpl⟩ := he
  let S := K ∩ u ⁻¹' ({e} : Set ℝ)
  have hS : IsCompact S := (isCompact_closedBall c r).of_isClosed_subset
    (hu.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) Set.inter_subset_left
  have pS : p ∈ S := ⟨hp,hpe⟩
  have obj : ContinuousOn (fun z => b z - γ*l z) K := hb.sub (continuousOn_const.mul hl)
  obtain ⟨x,hx,hm⟩ := hS.exists_isMaxOn ⟨p,pS⟩
    (obj.mono Set.inter_subset_left)
  have xk : x ∈ K := hx.1
  have xe : u x=e := hx.2
  have low : b p-γ*l p ≤ b x-γ*l x := hm pS
  rw [hpl,mul_zero,sub_zero] at low
  have high : b x-γ*l x ≤ b x := sub_le_self _ (mul_nonneg hγ.le (nn x))
  have xi : x ∈ ball c r := by
    apply hint x xk
    apply lt_of_le_of_lt _ (show F p < a from hpa)
    unfold F
    rw [xe,hpe]
    exact sub_le_sub le_rfl (low.trans high)
  refine ⟨x,(hs xk).1.1,xe,inside ?_,?_⟩
  · have close (q) (hq : q ∈ K) : |b q-b c|<ε := by
      rw [← Real.dist_eq]
      exact (hs hq).1.2
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [(abs_lt.mp (close x xk)).2,(abs_lt.mp (close p hp)).1]
  · rw [xe]
    change ∀ᶠ y in 𝓝[{z | u z = e}] x, b y-γ*l y ≤ b x-γ*l x
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds xi)] with y hy hy'
    exact hm (show y ∈ S from ⟨ball_subset_closedBall hy',hy⟩)

end
end Birrell.Decode
