module

public import Birrell.AnalyticBand

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} (m : Model v)

private theorem scalar (L' : L) (x : L' ex = 0) (y : L' ey = 0) :
    ∃ a : ℝ, L' = a • Z := by
  refine ⟨L' (0,0,1),ContinuousLinearMap.ext fun u => ?_⟩
  have k : u = u.1 • ex + u.2.1 • ey + u.2.2 • ((0,0,1) : Triple) := by
    ext <;> simp [ex,ey]
  change L' u = L' (0,0,1) * u.2.2
  conv_lhs => rw [k,map_add,map_add,map_smul,map_smul,map_smul,x,y]
  simp [mul_comm]

def energy (γ : ℝ) (z : Triple) := m.D z + γ/3*(m.f z*m.f z)

theorem energy_vertical {q : Domain} {γ : ℝ}
    (hd : DifferentiableAt ℝ m.D (point q)) (hf : DifferentiableAt ℝ m.f (point q))
    (sys : system m q = 0) (eq : γ*m.f (point q)=q.1.2*q.2.2.2) :
    ∃ a : ℝ, HasFDerivAt (energy m γ) (a • Z) (point q) := by
  let T := fderiv ℝ m.D (point q) + (γ/3) •
    (m.f (point q) • fderiv ℝ m.f (point q) + m.f (point q) • fderiv ℝ m.f (point q))
  have e : HasFDerivAt (energy m γ) T (point q) := hd.hasFDerivAt.add
    ((hf.hasFDerivAt.mul hf.hasFDerivAt).const_mul (γ/3))
  have val (u : Triple) : T u = grad m u q := by
    simp [T,grad,dir]
    linear_combination 2/3 * (fderiv ℝ m.f (point q) u) * eq
  obtain ⟨a,r⟩ := scalar T ((val ex).trans (congrArg Prod.fst sys))
    ((val ey).trans (congrArg (fun z : Triple => z.2.1) sys))
  exact ⟨a,e.congr_fderiv r⟩

theorem energy_identity : ∀ᶠ p in 𝓝 contact, ∀ γ : ℝ, 0 < m.f (localCoords v p) →
    profit γ p = R (costFor v p)-energy m γ (localCoords v p) := by
  have a := (localCoords_smooth v).continuousAt.tendsto
  rw [coords_contact] at a
  filter_upwards [m.left,a.eventually m.form] with p l h
  intro γ f
  change m.D (localCoords v p) = R (critical-(critical-costFor v p))-score3 (m.U (localCoords v p)) at h
  rw [l,sub_sub_cancel] at h
  rw [profit,energy,h,penalty3,cyclicLoss,m.amp,l]
  rw [m.amp,l] at f
  rw [max_eq_left f.le]
  ring

theorem proportional : ∀ᶠ p in 𝓝 contact, ∀ γ : ℝ, 0 < m.f (localCoords v p) →
    (∃ a : ℝ, HasFDerivAt (energy m γ) (a • Z) (localCoords v p)) →
    slope3 v p • fderiv ℝ (costFor v) p = fderiv ℝ (profit γ) p := by
  have a := (localCoords_smooth v).continuousAt.tendsto
  rw [coords_contact] at a
  filter_upwards [(cost_smooth v).eventually (by norm_num),score_smooth.eventually (by norm_num),
    (radial_cont v).eventually_ne (radial_nz v),cost_range v,
    (localCoords_smooth v).eventually (by norm_num),a.eventually m.af.eventually_analyticAt,
    (energy_identity m).eventually_nhds] with p u b nz h cu f l
  rintro γ pos ⟨s,d⟩
  have cr := u.differentiableAt (by norm_num)
  have df := cu.differentiableAt (by norm_num)
  have ra : DifferentiableAt ℝ R (costFor v p) := by
    have t : S (costFor v p)/3 ≠ 0 := by
      rw [← C_sq h.1 h.2];exact pow_ne_zero _ (C_pos h.1 h.2).ne'
    unfold R C
    have j : DifferentiableAt ℝ (fun x => S x / 3) (costFor v p) := by unfold S;fun_prop
    exact ((differentiableAt_const _).add (j.sqrt t)).div_const _
  have c : Z.comp (fderiv ℝ (localCoords v) p) = -fderiv ℝ (costFor v) p := by
    exact (Z.hasFDerivAt.comp p df.hasFDerivAt).unique (cr.hasFDerivAt.const_sub critical)
  have idp : profit γ =ᶠ[𝓝 p] (R ∘ costFor v) - (energy m γ ∘ localCoords v) := by
    filter_upwards [l,(f.continuousAt.comp cu.continuousAt).eventually (Ioi_mem_nhds pos)]
      with z az bz
    exact az γ bz
  have j := ((ra.hasDerivAt.comp_hasFDerivAt p cr.hasFDerivAt).sub
    (d.comp p df.hasFDerivAt)).congr_of_eventuallyEq idp
  have w : fderiv ℝ (profit γ) p =
      (deriv R (costFor v p) + s) • fderiv ℝ (costFor v) p := by
    rw [j.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    have q : Z (fderiv ℝ (localCoords v) p z) = -fderiv ℝ (costFor v) p z :=
      DFunLike.congr_fun c z
    simp [ContinuousLinearMap.comp_apply,q]
    ring
  have r := profit_axis γ j.differentiableAt (b.differentiableAt (by norm_num))
  rw [w] at r
  rw [w,slope3,← r]
  simp [mul_div_cancel_right₀ _ nz]

theorem stationary_of_grad (v : Budget) : ∀ᶠ p in 𝓝 contact, ∀ γ,
    slope3 v p • fderiv ℝ (costFor v) p = fderiv ℝ (profit γ) p →
    stationary3 (slope3 v p) (weightFor v p) γ p := by
  filter_upwards [score_smooth.eventually (by norm_num),loss_smooth.eventually (by norm_num),
    frozen_cost v] with p b l f
  intro γ g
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

end
end Birrell.Decode.LemmaFive
