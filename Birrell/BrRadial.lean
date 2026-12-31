module

public import Birrell.BrSmooth

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem cost_contact (v : Budget) : costFor v contact = critical := by
  rw [costFor,weight_zero]
  have l := cyclic_tail.self_of_nhds
  change tailCost (weightedH 0 (chart centerH)) = wtCost contact 0 at l
  rw [weighted_zero,chart_center,centre_values.1] at l
  exact l.symm

theorem score_contact : score3 contact= R critical := by
  change rawScore (chart centerH) = _
  rw [chart_center,centre_values.2]

theorem cost_lower (v : Budget) : ∀ᶠ p in 𝓝 contact, ∀ t : ℝ,
    (v=.mean → t=0) → wtCost p t ≤ costFor v p := by
  filter_upwards [cap_weight_optimum] with p h
  intro t ht
  cases v
  · rw [ht rfl]; exact le_rfl
  · rcases eq_or_ne t (tauHat p) with rfl|u
    · exact le_rfl
    · exact (h.2.2 t u).le

theorem cost_strict (v : Budget) :
    ∀ᶠ p in 𝓝 contact, p ≠ contact →
      tangentSlope critical * costFor v contact - score3 contact <
        tangentSlope critical * costFor v p - score3 p := by
  obtain ⟨k,hk,h⟩ := chart_growth
  have rc : Continuous replicate3 := by unfold replicate3;fun_prop
  have u : Tendsto replicate3 (𝓝 contact) (𝓝 centerH) := rc.tendsto contact
  filter_upwards [u.eventually h,cost_lower v,weight_region .mean] with p hp l r
  intro ne
  have nz : replicate3 p ≠ centerH := fun e => ne (congrArg extract3 e)
  have j := lt_of_lt_of_le (mul_pos hk (pow_pos (norm_sub_pos_iff.mpr nz) 2)) hp
  have a : 0 < tangentSlope critical := by
    have f : 0 < 1-2*critical := by linarith [critical_range.2]
    have c := C_pos critical_range.1.le critical_range.2.le
    unfold tangentSlope
    positivity
  have eq : tailCost (weightedH 0 (gram3 p)) = wtCost p 0 := r.2.self_of_nhds.2.2.2.1
  change 0 < (tangentSlope critical * tailCost (weightedH 0 (gram3 p)) - score3 p) -
    (tangentSlope critical * tailCost (weightedH 0 (chart centerH)) - score3 contact) at j
  rw [eq,weighted_zero,chart_center,centre_values.1] at j
  rw [cost_contact]
  exact lt_of_lt_of_le (sub_pos.mp j) (sub_le_sub (mul_le_mul_of_nonneg_left
    (l 0 (fun _ => rfl)) a.le) le_rfl)

theorem frozen_cost (v : Budget) :
    ∀ᶠ p in 𝓝 contact,
     (∀ᶠ q in 𝓝 p, tailCost (weightedH (weightFor v p) (gram3 q)) = wtCost q (weightFor v p)) ∧
     HasFDerivAt (fun q => wtCost q (weightFor v p)) (fderiv ℝ (costFor v) p) p := by
  have ct : Tendsto (fun p => (p,weightFor v p)) (𝓝 contact) (𝓝 (contact,0)) :=
    tendsto_id.prodMk_nhds (weight_tends v)
  filter_upwards [ct.eventually cyclic_tail.eventually_nhds,weight_region v,
      (cost_smooth v).eventually (by norm_num), (cost_lower v).eventually_nhds] with p h r hu m
  let t := weightFor v p
  have cp : ContinuousAt (fun q : Triple => (q,t)) p := by fun_prop
  refine ⟨cp.eventually h,?_⟩
  have pos : 0 < wtRad p t := r.2.self_of_nhds.2.2.2.2
  let f := fun q => wtCost q t
  have df : DifferentiableAt ℝ f p := by
    have a : DifferentiableAt ℝ (fun q => wtRad q t) p := by unfold wtRad;fun_prop
    unfold f wtCost wtK
    fun_prop (disch:=exact pos.ne')
  have l : IsLocalMin (fun q => costFor v q - f q) p := by
    filter_upwards [m] with q hq
    change costFor v p - costFor v p ≤ _
    rw [sub_self]
    exact sub_nonneg.mpr (hq _ (by intro hv;subst v;rfl))
  have eq := sub_eq_zero.mp (l.hasFDerivAt_eq_zero
    (((hu.differentiableAt (by norm_num)).hasFDerivAt).sub df.hasFDerivAt))
  rw [eq]
  exact df.hasFDerivAt


def axial (t : ℝ) : Triple := (0,1/2,t)
def axisR : Triple := (0,0,1)

theorem axial_zero (t : ℝ) : penalty3 (axial t)=0 := by
  have k := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h := Real.sqrt_nonneg (3:ℝ)
  have a : Real.sqrt (1+Real.sqrt 3*(1/2)) = (Real.sqrt 3+1)/2 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 (by nlinarith)
  have b : Real.sqrt (1-Real.sqrt 3*(1/2)) = (Real.sqrt 3-1)/2 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by nlinarith)).2 (by nlinarith)
  simp only [penalty3,axial,cyclicLoss,amplitude,sub_zero,mul_zero,add_zero,Real.sqrt_one,a,b]
  rw [show (Real.sqrt 3+1)/2-1-(Real.sqrt 3-1)/2=0 by ring]
  norm_num

theorem cost_axis (v : Budget) : fderiv ℝ (costFor v) contact axisR = -Real.sqrt 3/4 := by
  have a : HasDerivAt axial axisR (1/2) :=
    by
      have k := ((hasFDerivAt_const (𝕜:=ℝ) ((0:ℝ)) ((1:ℝ)/2)).prodMk
        ((hasFDerivAt_const (𝕜:=ℝ) ((1:ℝ)/2) ((1:ℝ)/2)).prodMk (hasFDerivAt_id _))).hasDerivAt
      exact k
  have eq := (frozen_cost v).self_of_nhds.2
  rw [weight_zero] at eq
  have d := eq.comp_hasDerivAt_of_eq (1/2) a rfl
  have u : HasDerivAt (fun r : ℝ => (2-Real.sqrt 3*(1/2)-Real.sqrt 3*r)/4)
      (-Real.sqrt 3/4) (1/2) := by
    simpa using! ((((hasDerivAt_id' ((1:ℝ)/2)).const_mul (Real.sqrt 3)).const_sub
      (2-Real.sqrt 3*(1/2))).div_const 4)
  apply d.unique
  apply u.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1/2 by norm_num)] with r hr
  have l : 0 < r := hr
  simp [axial,wtCost,wtRad,wtK,Real.sqrt_mul (by norm_num : (0:ℝ)≤3),
    Real.sqrt_sq l.le]

theorem zero_anchor (v : Budget) :
    ∀ U ∈ 𝓝 contact, ∀ᶠ e in 𝓝 (costFor v contact), ∃ p ∈ U, costFor v p=e ∧ penalty3 p=0 := by
  intro U hU
  let g := costFor v ∘ axial
  have ca : ContDiffAt ℝ 2 axial (1/2) := by unfold axial;fun_prop
  have a : HasDerivAt axial axisR (1/2) :=
    by
      have k := ((hasFDerivAt_const (𝕜:=ℝ) ((0:ℝ)) ((1:ℝ)/2)).prodMk
        ((hasFDerivAt_const (𝕜:=ℝ) ((1:ℝ)/2) ((1:ℝ)/2)).prodMk (hasFDerivAt_id _))).hasDerivAt
      exact k
  have k : ContDiffAt ℝ 2 g (1/2) := (cost_smooth v).comp (f:=axial) (1/2) ca
  have d := ((cost_smooth v).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (1/2) a rfl
  have h : HasStrictDerivAt g (-Real.sqrt 3/4) (1/2) := by
    apply k.hasStrictDerivAt _ (by norm_num)
    rw [← cost_axis v]; exact d
  have m : Filter.map g (𝓝 (1/2)) = 𝓝 (costFor v contact) := h.map_nhds_eq (by norm_num)
  rw [← m,eventually_map]
  filter_upwards [ca.continuousAt.eventually hU] with t ht
  exact ⟨axial t,ht,rfl,axial_zero t⟩

def slope3 (v : Budget) (p : Triple) :=
  fderiv ℝ score3 p axisR / fderiv ℝ (costFor v) p axisR

theorem radial_nz (v : Budget) : fderiv ℝ (costFor v) contact axisR ≠ 0 := by
  rw [cost_axis];norm_num

theorem radial_cont (v : Budget) :
    ContinuousAt (fun p => fderiv ℝ (costFor v) p axisR) contact :=
  ((cost_smooth v).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const

theorem slope_limit (v : Budget) : Tendsto (slope3 v) (𝓝 contact) (𝓝 (tangentSlope critical)) := by
  have c : ContinuousAt (slope3 v) contact :=
    (((score_smooth.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).div
      (radial_cont v) (radial_nz v))
  have h : IsLocalMin (fun x => tangentSlope critical * costFor v x - score3 x) contact := by
    filter_upwards [cost_strict v] with p hp
    rcases eq_or_ne p contact with rfl|hn
    · exact le_rfl
    · exact (hp hn).le
  have m := h.hasFDerivAt_eq_zero ((((cost_smooth v).differentiableAt
    (by norm_num)).hasFDerivAt.const_mul (tangentSlope critical)).sub
    (score_smooth.differentiableAt (by norm_num)).hasFDerivAt)
  have e : slope3 v contact = tangentSlope critical := by
    apply (div_eq_iff (radial_nz v)).2
    have q := DFunLike.congr_fun m axisR
    change tangentSlope critical * fderiv ℝ (costFor v) contact axisR -
      fderiv ℝ score3 contact axisR = 0 at q
    exact (sub_eq_zero.mp q).symm
  rw [← e]
  exact c.tendsto

def profit (γ : ℝ) (p : Triple) := score3 p-γ*penalty3 p

theorem profit_axis (γ : ℝ) {p : Triple} (h : DifferentiableAt ℝ (profit γ) p)
    (s : DifferentiableAt ℝ score3 p) :
    fderiv ℝ (profit γ) p axisR = fderiv ℝ score3 p axisR := by
  let f : ℝ → Triple := fun x => (p.1,p.2.1,x)
  have a : HasDerivAt f axisR p.2.2 :=
    ((hasFDerivAt_const (𝕜:=ℝ) p.1 p.2.2).prodMk
      ((hasFDerivAt_const (𝕜:=ℝ) p.2.1 p.2.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) p.2.2))).hasDerivAt
  have g := h.hasFDerivAt.comp_hasDerivAt_of_eq p.2.2 a rfl
  have d := s.hasFDerivAt.comp_hasDerivAt_of_eq p.2.2 a rfl
  exact g.unique (d.sub_const (γ*penalty3 p))

theorem critical_gradient {v : Budget} {p : Triple} {γ : ℝ}
    (nu : fderiv ℝ (costFor v) p axisR ≠ 0)
    (u : ContDiffAt ℝ 2 (costFor v) p) (s : ContDiffAt ℝ 2 score3 p)
    (l : ContDiffAt ℝ 1 penalty3 p)
    (m : IsLocalMaxOn (profit γ) {x | costFor v x = costFor v p} p) :
    slope3 v p • fderiv ℝ (costFor v) p = fderiv ℝ (profit γ) p := by
  have n : ContDiffAt ℝ 1 (profit γ) p :=
    (s.of_le (by norm_num)).sub (contDiffAt_const.mul l)
  have r := profit_axis γ (n.differentiableAt (by norm_num)) (s.differentiableAt (by norm_num))
  have extm : IsLocalExtrOn (profit γ) {x | costFor v x = costFor v p} p := Or.inr m
  obtain ⟨a,b,ne,w⟩ := extm.exists_multipliers_of_hasStrictFDerivAt_1d
    (u.hasStrictFDerivAt_fderiv (by norm_num)) (n.hasStrictFDerivAt_fderiv (by norm_num))
  have eq (x : Triple) : a * fderiv ℝ (costFor v) p x + b * fderiv ℝ (profit γ) p x = 0 :=
    DFunLike.congr_fun w x
  have ax := eq axisR
  rw [r] at ax
  have nb : b≠0 := by
    rintro rfl
    simp only [zero_mul,add_zero,mul_eq_zero,nu,or_false] at ax
    exact ne (by simp [ax])
  apply DFunLike.ext
  intro x
  change slope3 v p * fderiv ℝ (costFor v) p x = fderiv ℝ (profit γ) p x
  rw [slope3,div_mul_eq_mul_div,div_eq_iff nu]
  apply mul_left_cancel₀ nb
  linear_combination fderiv ℝ (costFor v) p x * ax - fderiv ℝ (costFor v) p axisR * eq x

end
end Birrell.Decode
