module

public import Birrell.BrChoice
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LagrangeMultipliers

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem hinge_smooth : ContDiff ℝ 1 (fun x : ℝ => (max x 0)^2) := by
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max x 0) x := by
    have u (h : 0 ≤ x) : HasDerivAt (fun y : ℝ => y^2) (2*max x 0) x := by
      simpa [max_eq_left h] using! (hasDerivAt_id' x).pow 2
    have v (h : x ≤ 0) : HasDerivAt (fun _ : ℝ => (0:ℝ)^2) (2*max x 0) x := by
      rw [max_eq_right h,mul_zero]
      exact hasDerivAt_const _ _
    rcases lt_trichotomy x 0 with l|rfl|r
    · apply (v l.le).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds l] with y hy
      rw [max_eq_right (le_of_lt hy)]
    · rw [← hasDerivWithinAt_univ,← (show Set.Iic (0:ℝ) ∪ Set.Ici (0:ℝ) = Set.univ from Set.Iic_union_Ici)]
      exact ((v le_rfl).hasDerivWithinAt.congr (fun y hy => by rw [max_eq_right hy]) (by simp)).union
        ((u le_rfl).hasDerivWithinAt.congr (fun y hy => by rw [max_eq_left hy]) (by simp))
    · apply (u r.le).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds r] with y hy
      rw [max_eq_left (le_of_lt hy)]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (d x).differentiableAt,?_⟩
  rw [show deriv (fun x : ℝ => (max x 0)^2) = fun x => 2*max x 0 from funext fun x => (d x).deriv]
  fun_prop

theorem loss_smooth : ContDiffAt ℝ 1 penalty3 contact := by
  have a : ContDiffAt ℝ 1 (fun p : Triple => amplitude p.1 p.2.1) contact := by
    have r := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    unfold amplitude
    fun_prop (disch:= (norm_num [contact] <;> nlinarith [Real.sqrt_nonneg (3:ℝ)]))
  exact (hinge_smooth.contDiffAt.comp _ a).div_const 3

theorem score_smooth : ContDiffAt ℝ 2 score3 contact :=
  smooth_score_at ((chart_smooth _).comp _ (show ContDiffAt ℝ 2 replicate3 contact by
    unfold replicate3;fun_prop)) (fun p => chart_herm _) (by
      change tube (chart centerH);rw [chart_center];exact centre_mem)

theorem weight_zero (v : Budget) : weightFor v contact=0 := by
  cases v
  · rfl
  · exact wt_contact.2.2

theorem weight_smooth (v : Budget) : ContDiffAt ℝ 2 (weightFor v) contact := by
  cases v
  · exact contDiffAt_const
  · have g := wt_contact.1
    have d := wt_contact.2.1
    have a : ContDiff ℝ 2 wtA := by unfold wtA;fun_prop
    have b : ContDiff ℝ 2 wtB := by unfold wtB;fun_prop
    have c : ContDiff ℝ 2 wtC := by unfold wtC;fun_prop
    have k : ContDiff ℝ 2 wtK := by unfold wtK;fun_prop
    have h : ContDiff ℝ 2 wtDisc := (a.mul c).sub (b.pow 2)
    have t : ContDiff ℝ 2 wtGap := a.sub (k.pow 2)
    have s : ContDiffAt ℝ 2 wtS contact :=
      (h.contDiffAt.div t.contDiffAt g.ne').sqrt (div_pos d g).ne'
    exact ((k.contDiffAt.mul s).sub b.contDiffAt).div a.contDiffAt (wtA_pos g).ne'

theorem cost_smooth (v : Budget) : ContDiffAt ℝ 2 (costFor v) contact := by
  have s := weight_smooth v
  have r : 0 < wtRad contact (weightFor v contact) := by
    rw [weight_zero];norm_num [wtRad,contact]
  have h : ContDiffAt ℝ 2 (fun p => wtRad p (weightFor v p)) contact := by
    unfold wtRad;fun_prop
  exact (((contDiffAt_const.sub ((contDiffAt_const.sub s).mul
    (show ContDiffAt ℝ 2 wtK contact by unfold wtK;fun_prop))).sub (h.sqrt r.ne')).div_const 4)

end
end Birrell.Decode
