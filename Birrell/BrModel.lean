module

public import Birrell.BrFactor
public import Birrell.BrRadial

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem C_at_contact : C critical = Real.sqrt 2/2 := by
  have h := C_sq critical_range.1.le critical_range.2.le
  rw [S,critical] at h
  have k : (C critical)^2 = 1/2 := by
    rw [critical]
    linear_combination h - 1/6*Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have u := C_pos critical_range.1.le critical_range.2.le
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]

theorem P_at_contact : biasP contact = Real.sqrt 2 := by
  change 4*(score3 contact-1/2)=_
  rw [score_contact,R,C_at_contact];ring

theorem rad_at_contact : rad3 contact=1/2 := by
  have r : wtC contact=(Real.sqrt 3/2)^2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num [wtC,contact]
  rw [rad3,r,Real.sqrt_sq (by positivity)]
  field_simp

theorem capDen_at_contact : capDen contact = Real.sqrt 3 := by
  have a : wtGap contact=1 := by
    norm_num [wtGap,wtK,wtA,contact,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have b : wtS contact = Real.sqrt 3/2 := by
    rw [wtS,a,div_one,show wtDisc contact=(Real.sqrt 3/2)^2 by
      rw [div_pow,Real.sq_sqrt (by norm_num)]
      norm_num [wtDisc,wtA,wtB,wtC,contact],Real.sqrt_sq (by positivity)]
  have k := (div_eq_iff (show Real.sqrt 3≠0 by positivity)).mp rad_at_contact
  rw [capDen,b,a,k]
  simp only [wtK,wtA,wtB,contact]
  ring

theorem meanDen_at_contact : meanDen contact=8*Real.sqrt 2 ∧ pairFactor contact=1 := by
  have h : biasC contact=3/2 := by norm_num [biasC,contact]
  have a : aPair contact=1/4 := by rw [aPair,mid3,off3,rad_at_contact];norm_num [contact]
  norm_num [meanDen,pairFactor,cost_contact,C_at_contact,P_at_contact,h,a,Real.sq_sqrt
    (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · linear_combination 8*Real.sqrt 2*Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def capMultiplier (p : Triple) :=
  (1-costFor .cap p-costFor .mean p) /
    (3*(C (costFor .cap p)+C (costFor .mean p))*capDen p)

def deficitForm (v : Budget) (p : Triple) (x y : ℝ) :=
  meanNumer p x y / meanDen p + match v with
  | .mean => 0
  | .cap => capMultiplier p*(2*(1+p.1)*x+6*rad3 p*y)^2

theorem capMultiplier_contact : capMultiplier contact=Real.sqrt 2/12 := by
  rw [capMultiplier,cost_contact,cost_contact,C_at_contact,capDen_at_contact,critical]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    congrArg (fun t : ℝ => t * Real.sqrt 3) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

theorem deficit_contact (v : Budget) (x y : ℝ) :
    deficitForm v contact x y = binaryForm v x y := by
  have km : kFirst contact=2 := by norm_num [kFirst,contact]
  have mm : mid3 contact=1/2 := by rw [mid3,rad_at_contact];norm_num [contact]
  have inv : (8*Real.sqrt 2)⁻¹=Real.sqrt 2/16 := by
    rw [inv_eq_iff_eq_inv]
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [deficitForm.eq_def,meanNumer,meanDen_at_contact.1,meanDen_at_contact.2,km,mm,
    P_at_contact,Real.sq_sqrt (by norm_num),div_eq_mul_inv _ (8*Real.sqrt 2),inv]
  cases v
  · simp only [binaryForm];ring
  · simp only [binaryForm,capMultiplier_contact,rad_at_contact]
    simp only [contact];ring

theorem cap_correction {p : Triple} (g : 0 < wtGap p) (d : 0 < wtDisc p)
    (n : 0 < capDen p) (r : ∀ v, 0 ≤ costFor v p ∧ costFor v p ≤ 1/2) :
    R (costFor .cap p)-R (costFor .mean p)=
      capMultiplier p * (2*(1+p.1)*p.1+6*rad3 p*off3 p)^2 := by
  have a (v) := C_pos (r v).1 (r v).2
  have b (v) := C_sq (r v).1 (r v).2
  have h : (R (costFor .cap p)-R (costFor .mean p))*
      (3*(C (costFor .cap p)+C (costFor .mean p))) =
      (1-costFor .cap p-costFor .mean p)*(4*(costFor .cap p-costFor .mean p)) := by
    unfold R
    simp only [S] at b
    linear_combination (3/2)*b .cap - (3/2)*b .mean
  rw [capMultiplier,div_mul_eq_mul_div]
  apply (eq_div_iff (mul_pos (mul_pos (by norm_num : (0:ℝ)<3)
    (add_pos (a .cap) (a .mean))) n).ne').2
  rw [← mul_assoc,h,mul_assoc,cap_rationalized g d]
  ring

theorem cost_range (v : Budget) :
    ∀ᶠ p in 𝓝 contact, 0 ≤ costFor v p ∧ costFor v p ≤ 1/2 := by
  have h := (cost_smooth v).continuousAt.tendsto
  rw [cost_contact] at h
  filter_upwards [h.eventually (Ioo_mem_nhds critical_range.1 critical_range.2)] with p hp
  exact ⟨le_of_lt hp.1,le_of_lt hp.2⟩

theorem deficit_exact :
    ∀ᶠ p in 𝓝 contact, ∀ v, R (costFor v p)-score3 p = deficitForm v p p.1 (off3 p) := by
  have pc : ContinuousAt biasP contact := (continuousAt_const.mul
    (score_smooth.continuousAt.sub continuousAt_const))
  have cn : ContinuousAt (fun p => C (costFor .mean p)) contact := by
    have u := (cost_smooth .mean).continuousAt
    unfold C S;fun_prop
  have mn : ContinuousAt meanDen contact := by
    have c : Continuous biasC := by unfold biasC;fun_prop
    unfold meanDen;fun_prop
  have pn : ContinuousAt capDen contact := by
    have t : ContinuousAt wtS contact := by
      have u : Continuous wtDisc := by unfold wtDisc wtA wtB wtC;fun_prop
      have g : Continuous wtGap := by unfold wtGap wtA wtK;fun_prop
      exact (u.continuousAt.div g.continuousAt wt_contact.1.ne').sqrt
    unfold capDen wtGap wtA wtK wtB wtC
    fun_prop
  have g : Continuous wtGap := by unfold wtGap wtA wtK;fun_prop
  have d : Continuous wtDisc := by unfold wtDisc wtA wtB wtC;fun_prop
  filter_upwards [cyclic_bias,cost_range .mean,cost_range .cap,
    pc.eventually_ne (by rw [P_at_contact];positivity : biasP contact≠0),
    mn.eventually_ne (by rw [meanDen_at_contact.1];positivity : meanDen contact≠0),
    pn.eventually (Ioi_mem_nhds (show 0 < capDen contact by rw [capDen_at_contact];positivity)),
    g.continuousAt.eventually (Ioi_mem_nhds wt_contact.1),
    d.continuousAt.eventually (Ioi_mem_nhds wt_contact.2.1)] with p poly m c a b k u t
  have e := (eq_div_iff b).mpr (mean_rationalized m.1 m.2 a poly)
  have r := cap_correction u t k (by intro v;cases v;exact m;exact c)
  intro v
  cases v
  · exact e.trans (by simp [deficitForm])
  · simp only [deficitForm]
    linarith only [r,e]

end
end Birrell.Decode
