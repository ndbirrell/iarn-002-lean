module

public import Birrell.CurvStationary
public import Birrell.CurvPhysical

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

/-- A stationary cyclic point controls every feasible pure component
near every contact. Neither the neighbourhood nor the condition of
closeness depends on the penalty. -/
theorem stationary_support :
    ∃ N : Set Data, IsOpen N ∧ (∀ z ∈ feasible, defect critical z=0 → z ∈ N) ∧
    ∀ᶠ w : Parameters × Triple in 𝓝 (centre,contact), ∀ γ : ℝ, 0 ≤ γ →
      stationary3 w.1.2.2.1 w.1.2.2.2 γ w.2 →
      w.1.2.2.1*w.1.1-w.1.2.1 ≤ objective3 w.1.2.2.1 w.1.2.2.2 γ w.2 →
      ∀ z ∈ feasible, z ∈ N →
        supports w.1.1 γ w.1.2.1 w.1.2.2.1 w.1.2.2.2 z := by
  obtain ⟨r,hr,reg⟩ := support_region
  obtain ⟨d,hd,hv⟩ := Metric.mem_nhds_iff.mp valid_near
  let b := min r d
  have hb : 0 < b := lt_min hr hd
  obtain ⟨N,op,cov,place⟩ := gauge_near b hb
  refine ⟨N,op,cov,?_⟩
  have c : Tendsto (fun w : Parameters × Triple => w.1.2.2) (𝓝 (centre,contact)) (𝓝 contactPair) :=
    (show Continuous (fun w : Parameters × Triple => w.1.2.2) by fun_prop).tendsto _
  have k : Tendsto (fun w : Parameters × Triple => replicate3 w.2) (𝓝 (centre,contact)) (𝓝 centerH) :=
    (show Continuous (fun w : Parameters × Triple => replicate3 w.2) by unfold replicate3;fun_prop).tendsto _
  filter_upwards [c.eventually reg,k.eventually (Metric.ball_mem_nhds _ hb)] with w hw hp
  obtain ⟨hs,hl,hr',cf,good⟩ := hw
  have sub : patch b ⊆ patch r := Set.image_mono (Metric.ball_subset_ball (min_le_left _ _))
  have cv : Convex ℝ (patch b) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a t ha ht hat
    exact ⟨_,(convex_ball centerH b) hx hy ha ht hat,chart_affine x y hat⟩
  have valid (x) (hx : x ∈ Metric.ball centerH b) : validModes (extract3 x) :=
    hv (Metric.ball_subset_ball (min_le_right _ _) hx)
  intro γ hg st hval z hz hn
  refine scalar_support hz hg (fun H => -functional w.1.2.2.1 w.1.2.2.2 H)
    (patch b) ?_ rot_patch ?_ (cf.subset sub cv) ?_ ?_
  · intro m _
    obtain ⟨p,u,pm,hu,x,hx,e⟩ := place z hz hn m
    have u' := good _ (sub (show chart x ∈ patch b from ⟨_,hx,rfl⟩))
    refine ⟨p,u,pm,hu,⟨_,hx,e⟩,?_⟩
    rw [← pm,← e]
    exact physical_bound hz hu hs hl hr' e u'.1 u'.2.2
  · intro H h
    exact congrArg Neg.neg (functional_rotate (good H (sub h)).2.1.posSemidef _ _)
  · intro H h
    obtain ⟨i,j,_⟩ := good H (sub h)
    exact ⟨i,(Matrix.isUnit_iff_isUnit_det _).mp j.isUnit⟩
  · rintro _ ⟨x,hx,rfl⟩ hc
    have rep := cyclic_coordinates hc
    have q := (cyclic_min hg (cf.subset sub cv) hp (show replicate3 (extract3 x) ∈
        Metric.ball centerH b from rep.symm ▸ hx) (valid _ hp) (valid _ hx) st)
    have u : (chart x 0 1).re=(extract3 x).1 := by simp [chart,extract3]
    have v : (chart x 0 1).im=(extract3 x).2.1 := by simp [chart,extract3]
    rw [u,v]
    unfold objective3 at q hval
    rw [rep] at q
    linarith only [q,hval]

end
end Birrell.Decode
