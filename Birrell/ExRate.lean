module

public import Birrell.ExGap
public import Birrell.ExRecovery
public import Birrell.ExObstruction

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem contact_distance {e : ℝ} (lt : e < critical) :
    1/4+(critical-e) ≤ (1-2*e)^2/3 := by
  unfold critical at *
  have h : (3:ℝ)/2 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
    mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr lt.le),sq_nonneg ((2-Real.sqrt 3)/4-e)]

theorem cost_and_loss {e : ℝ} (lo : 0 ≤ e) (lt : e < critical) :
    ∀ z ∈ feasible, (critical-e)^2/10000 ≤ 1*defect e z + loss z := by
  intro z hz
  have hi := lt.trans critical_range.2
  have ln : 0 ≤ loss z := loss_nonneg (fun i => (letters4_pure (diag_weighted.mp hz.1) i).1) hz.2.2
  have dn := (defect_zero lo hi hz).1
  obtain ⟨i,j,ne,ob⟩ := obstruction hz.1 hz.2.2
  change overlap z.1 i j ≤ (1/2+2*Real.sqrt (loss z))^2 at ob
  have recov := recover_lower lo hi.le hz i j ne
  let d := critical-e
  have dd : 0 < d := sub_pos.mpr lt
  have dh : d < 1 := by unfold d;linarith [critical_range.2]
  by_contra! h
  change d^2/10000 > 1*defect e z + loss z at h
  have a : Real.sqrt (loss z) ≤ d/100 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  have b : Real.sqrt (defect e z) ≤ d/100 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  have step : (1/2+2*Real.sqrt (loss z))^2 ≤ (1/2+2*(d/100))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have gap : 1/4+d ≤ (1-2*e)^2/3 := contact_distance lt
  nlinarith only [step,ob,recov,b,gap,dd,mul_lt_mul_of_pos_left dh dd]

/-- A uniform lower bound independent of the cyclic-optimizer argument. -/
theorem quadratic_lower (v : Budget) {e γ : ℝ} (lo : 0 ≤ e) (lt : e < critical) (hg : 0 < γ) :
    γ/(1+γ)*(critical-e)^2/120000 ≤ optimizedGap v e γ := by
  have hi := lt.trans critical_range.2
  have t := lift_cert lo hi one_pos (cost_and_loss lo lt)
  rw [optimizedGap,le_sub_comm]
  apply csSup_le (show (attainable v .three e γ).Nonempty from
    ⟨_,_,_,three_at_ceiling v lo hi.le,rfl⟩)
  rintro _ ⟨p,l,s,rfl⟩
  have b := s.support hi.le (r:=(critical-e)^2/10000) (s:=1) one_pos.le
    (by simpa using t v)
  have z : 0 ≤ R e-p := sub_nonneg.mpr (s.ceiling lo hi.le)
  have g := mul_le_mul_of_nonneg_right (C_le lo hi.le) z
  have y : (critical-e)^2/10000 ≤ 12*(R e-p)+l := by linarith
  change p-γ*l ≤ R e - _
  rw [le_sub_comm]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left y hg.le,s.nonneg,mul_nonneg (sq_nonneg γ) s.nonneg,
    mul_nonneg hg.le s.nonneg]

theorem contact_modulus {e : ℝ} (lo : 0 ≤ e) (lt : e < critical) :
    Real.sqrt (2*(1-e)) - 1 - Real.sqrt (2*e) ≤ 9*(critical-e) := by
  have sc : 1/4 ≤ Real.sqrt (2*critical) := by
    have r : Real.sqrt 3 ≤ 7/4 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    apply Real.le_sqrt_of_sq_le
    unfold critical
    linarith
  have tc : 1 ≤ Real.sqrt (2*(1-critical)) := by
    apply Real.le_sqrt_of_sq_le
    linarith [critical_range.2]
  have st : Real.sqrt (2*(1-critical)) - 1 - Real.sqrt (2*critical) ≤ 0 :=
    le_of_not_gt (mt (below_threshold critical_range.1.le critical_range.2.le).mp (lt_irrefl _))
  have a : Real.sqrt (2*(1-e)) ≤ Real.sqrt (2*(1-critical)) + (critical-e) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*(1-critical) by linarith [critical_range.2]),
      sq_nonneg (critical-e),mul_le_mul_of_nonneg_right tc (sub_nonneg.mpr lt.le)]
  have b : Real.sqrt (2*critical) ≤ Real.sqrt (2*e) + 8*(critical-e) := by
    have m := Real.sqrt_le_sqrt (show 2*e ≤ 2*critical by linarith)
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*e by positivity),
      Real.sq_sqrt (show 0 ≤ 2*critical by linarith),
      mul_le_mul_of_nonneg_right (show 1/4 ≤ Real.sqrt (2*critical)+Real.sqrt (2*e)
        by linarith [Real.sqrt_nonneg (2*e)]) (sub_nonneg.mpr m)]
  linarith

theorem quadratic_upper (v : Budget) {e γ : ℝ} (lo : 0 ≤ e) (lt : e < critical) (hg : 0 < γ) :
    optimizedGap v e γ ≤ 27*γ*(critical-e)^2 := by
  apply (gap_bounds v lo (lt.trans critical_range.2).le hg).2.trans
  have b : L3 e ≤ 27*(critical-e)^2 := by
    have r := (below_threshold lo (lt.trans critical_range.2).le).mpr lt
    rw [L3,max_eq_left r.le]
    nlinarith [pow_le_pow_left₀ r.le (contact_modulus lo lt) 2]
  linarith [mul_le_mul_of_nonneg_left b hg.le]

end
end Birrell.Decode
