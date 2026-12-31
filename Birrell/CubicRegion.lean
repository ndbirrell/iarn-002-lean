module

public import Birrell.CubicError
public import Birrell.CubicInverse

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-- Properties on a fixed neighbourhood of contact. The first
implication controls an optimizing point. The second can be used
at either point, with the same error constant. -/
structure ComparisonRegion (v : Budget) (M : ℝ) (p : Triple) : Prop where
  optimizer : ∀ δ γ : ℝ, 0 < δ → δ < 1/216 → δ < critical → 0 < γ →
    costFor v p = critical-δ →
    optimizedGap v (critical-δ) γ = R (critical-δ)-profit γ p →
    ‖localCoords v p‖ ≤ 40000*δ
  bounds : ∀ δ : ℝ, 0 < δ → costFor v p=critical-δ →
    ‖localCoords v p‖ ≤ 40000*δ → CyclicBounds v p δ (M*δ)
  feasible : ∀ e, costFor v p=e → ∃ c : Choice v e, ∀ γ, c.value γ = profit γ p

theorem comparison_region (v : Budget) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in 𝓝 contact, ComparisonRegion v M p := by
  obtain ⟨A,ha,hA⟩ := relative_binary v
  obtain ⟨B,hb,hB⟩ := amplitude_change_budget v
  obtain ⟨K,hk,hK,_⟩ := invert_coords v
  let L := K*40000
  have hl : 0 < L := by unfold L;positivity
  let M := max (A*L) (B*L^2/(3*kappa))
  have hm : 0 < M := lt_max_of_lt_left (by positivity)
  have ma : A*L ≤ M := le_max_left _ _
  have mb : B*L^2 ≤ 3*kappa*M := by
    rw [mul_comm (3*kappa)]
    exact (div_le_iff₀ (mul_pos (by norm_num) kappa_pos)).mp (le_max_right _ _)
  have u : ∀ᶠ p in 𝓝 contact, A*‖p-contact‖ ≤ 1/2 := by
    have f : Continuous (fun p : Triple => A*‖p-contact‖) := by fun_prop
    exact ((f.tendsto contact).eventually (Iio_mem_nhds
      (show A*‖contact-contact‖ < 1/2 by norm_num))).mono fun _ h => le_of_lt h
  refine ⟨M,hm,?_⟩
  filter_upwards [hA,hB,hK,u,cyclic_value v] with p b f r s c
  refine ⟨fun _ _ hd sm he hg hc h => optimizer_size hd sm he hg hc h s b,?_,c⟩
  intro δ hd hc hz
  have d : ‖p-contact‖ ≤ L*δ := by
    rw [show L=K*40000 from rfl,mul_assoc]
    exact r.trans (mul_le_mul_of_nonneg_left hz hk.le)
  exact cyclic_bounds ha hb hd ma mb hc d b f

/-- The inverse function theorem lifts every sufficiently small
comparison tuple back to a physical point of the same prescribed cost. -/
theorem comparison_lift (v : Budget) {M : ℝ}
    (h : ∀ᶠ p in 𝓝 contact, ComparisonRegion v M p) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ x y : ℝ, ‖(x,y,δ)‖ ≤ 40000*δ →
      ∃ p : Triple, ComparisonRegion v M p ∧ costFor v p=critical-δ ∧
        p.1=x ∧ off3 p=y ∧ CyclicBounds v p δ (M*δ) := by
  obtain ⟨_,_,_,lift⟩ := invert_coords v
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (lift _ h)
  refine ⟨r/40000,by positivity,?_⟩
  intro δ hd hu x y hs
  have near : (x,y,δ) ∈ Metric.ball (0:Triple) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hs.trans_lt (by linarith)
  obtain ⟨p,hp,hz⟩ := inside near
  change ComparisonRegion v M p at hp
  have z : critical-costFor v p=δ := congrArg (fun w : Triple => w.2.2) hz
  have cost : costFor v p=critical-δ := by linarith
  refine ⟨p,hp,cost,congrArg Prod.fst hz,congrArg (fun w : Triple => w.2.1) hz,
    hp.bounds δ hd cost ?_⟩
  rw [hz]
  exact hs

end
end Birrell.Decode
