module

public import Birrell.CubicInverse

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
open scoped ContDiff
noncomputable section

/-- Around the common contact all three square roots are regular. -/
theorem amp_analytic : AnalyticAt ℝ (fun p : Triple => amplitude p.1 p.2.1) contact := by
  apply ContDiffAt.analyticAt
  have r := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold amplitude
  fun_prop (disch := (norm_num [contact] <;> nlinarith [Real.sqrt_nonneg (3:ℝ)]))

theorem rad_analytic : ContDiffAt ℝ ω rad3 contact := by
  have a : ContDiffAt ℝ ω (fun p => Real.sqrt (wtC p)) contact :=
    (show ContDiffAt ℝ ω wtC contact by unfold wtC;fun_prop).sqrt
      (by norm_num [wtC,contact])
  exact a.div_const (Real.sqrt 3)

private theorem weightS_analytic : ContDiffAt ℝ ω wtS contact := by
  have g := wt_contact.1
  have d := wt_contact.2.1
  have t : ContDiffAt ℝ ω wtGap contact := by unfold wtGap wtK wtA;fun_prop
  have h : ContDiffAt ℝ ω wtDisc contact := by unfold wtDisc wtB wtC wtA;fun_prop
  exact (h.div t g.ne').sqrt (div_pos d g).ne'

private theorem weight_analytic (v : Budget) : ContDiffAt ℝ ω (weightFor v) contact := by
  cases v
  · exact contDiffAt_const
  · have s := weightS_analytic
    have a : ContDiffAt ℝ ω wtA contact := by unfold wtA;fun_prop
    have b : ContDiffAt ℝ ω wtB contact := by unfold wtB;fun_prop
    have k : ContDiffAt ℝ ω wtK contact := by unfold wtK;fun_prop
    exact ((k.mul s).sub b).div a (wtA_pos wt_contact.1).ne'

theorem cost_analytic (v : Budget) : ContDiffAt ℝ ω (costFor v) contact := by
  have s := weight_analytic v
  have r : 0 < wtRad contact (weightFor v contact) := by
    rw [weight_zero];norm_num [wtRad,contact]
  have h : ContDiffAt ℝ ω (fun p => wtRad p (weightFor v p)) contact := by
    unfold wtRad;fun_prop
  exact (((contDiffAt_const.sub ((contDiffAt_const.sub s).mul
    (show ContDiffAt ℝ ω wtK contact by unfold wtK;fun_prop))).sub (h.sqrt r.ne')).div_const 4)

theorem coords_analytic (v : Budget) : AnalyticAt ℝ (localCoords v) contact := by
  apply ContDiffAt.analyticAt
  have a := rad_analytic
  have b := cost_analytic v
  unfold localCoords off3
  fun_prop

theorem scoreBound_analytic (v : Budget) :
    ContDiffAt ℝ ω (fun p => C (costFor v p)) contact := by
  have h := cost_analytic v
  have k : 0 < S (costFor v contact) / 3 := by
    rw [cost_contact,← C_sq critical_range.1.le critical_range.2.le,C_at_contact]
    positivity
  exact (show ContDiffAt ℝ ω (fun p => S (costFor v p)/3) contact by
    unfold S;fun_prop).sqrt k.ne'

theorem capMultiplier_analytic : ContDiffAt ℝ ω capMultiplier contact := by
  have s := weightS_analytic
  have a : ContDiffAt ℝ ω capDen contact := by
    have r : ContDiffAt ℝ ω (fun p => Real.sqrt (wtC p)) contact :=
      (show ContDiffAt ℝ ω wtC contact by unfold wtC;fun_prop).sqrt
        (by norm_num [wtC,contact])
    unfold capDen wtGap wtK wtA wtB
    fun_prop
  have b := cost_analytic .mean
  have c := cost_analytic .cap
  have d := scoreBound_analytic .mean
  have e := scoreBound_analytic .cap
  unfold capMultiplier
  exact ((contDiffAt_const.sub c).sub b).div ((contDiffAt_const.mul (e.add d)).mul a)
    (by rw [cost_contact,cost_contact,C_at_contact,capDen_at_contact];positivity)

end
end Birrell.Decode
