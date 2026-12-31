module

public import Birrell.ExModel
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Asymptotics.Ring

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

/-- Mean bias of the frame with weights (0,1/2,1/2). -/
def squareBias (e : ℝ) :=
  (Real.sqrt (1-(1-2*e)^2)+2*Real.sqrt (1-(1-2*e)^2/2))/3

/-- Rationalization removes the fourth-order zero of the square deficit. -/
private def squareFactor (e : ℝ) :=
  (1/(3*(C e + Real.sqrt (1-(1-2*e)^2))))^2 +
  2*(1/(6*(C e + Real.sqrt (1-(1-2*e)^2/2))))^2

private theorem square_identity {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    6*C e*(C e-squareBias e)=(1-2*e)^4*squareFactor e := by
  let x := Real.sqrt (1-(1-2*e)^2)
  let y := Real.sqrt (1-(1-2*e)^2/2)
  have s : C e ^ 2 = 1-2*(1-2*e)^2/3 := by rw [C_sq lo hi,S];ring
  have cp := C_pos lo hi
  have u : 0 ≤ 1-(1-2*e)^2 := by nlinarith
  have hx : x ^ 2 = 1-(1-2*e)^2 := Real.sq_sqrt u
  have hy : y ^ 2 = 1-(1-2*e)^2/2 := Real.sq_sqrt (by linarith)
  have xp : 0 < C e + x := add_pos_of_pos_of_nonneg cp (Real.sqrt_nonneg _)
  have yp : 0 < C e + y := add_pos_of_pos_of_nonneg cp (Real.sqrt_nonneg _)
  have dx : C e-x = (1-2*e)^2 * (1/(3*(C e+x))) := by
    rw [← mul_div_assoc,mul_one]
    apply (eq_div_iff (by positivity)).mpr
    linear_combination 3*s-3*hx
  have dy : C e-y = -(1-2*e)^2 * (1/(6*(C e+y))) := by
    rw [← mul_div_assoc,mul_one]
    apply (eq_div_iff (by positivity)).mpr
    linear_combination 6*s-6*hy
  have h : 6*C e*(C e-squareBias e) = (C e-x)^2 + 2*(C e-y)^2 := by
    change 6*C e*(C e-(x+2*y)/3)=_
    linear_combination 3*s-hx-2*hy
  rw [h,dx,dy]
  change _=(1-2*e)^4*((1/(3*(C e+x)))^2+2*(1/(6*(C e+y)))^2)
  ring

theorem square_deficit_pos {e : ℝ} (lo : 0 ≤ e) (hi : e < 1/2) :
    0 < 6*C e*(C e-squareBias e) := by
  rw [square_identity lo hi.le,squareFactor]
  have cp := C_pos lo hi.le
  have d : 0 < 1-2*e := by linarith
  positivity

/-- The square witness has fourth-order deficit, with coefficient 1/24. -/
theorem square_limit :
    Tendsto (fun e : ℝ => 6*C e*(C e-squareBias e)/(1-2*e)^4)
      (𝓝[<] (1/2:ℝ)) (𝓝 (1/24)) := by
  have cont : ContinuousAt squareFactor (1/2) := by
    unfold squareFactor C S
    fun_prop (disch := norm_num)
  have v : squareFactor (1/2)=1/24 := by norm_num [squareFactor,C,S]
  have lim : Tendsto squareFactor (𝓝[<] (1/2:ℝ)) (𝓝 (1/24)) := by
    rw [← v]
    exact cont.tendsto.mono_left nhdsWithin_le_nhds
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with e h l
  have hi : e < 1/2 := h
  have d : 0 < 1-2*e := by linarith
  rw [square_identity (le_of_lt l) hi.le,mul_comm, mul_div_cancel_right₀ _ (by positivity)]

open Asymptotics

/-- The sharper remainder used in the manuscript follows by differentiating
the rationalized factor in t = D², without expanding a difference of roots. -/
theorem square_remainder :
    (fun e : ℝ => 6*C e*(C e-squareBias e)-(1-2*e)^4/24)
      =O[𝓝[<] (1/2 : ℝ)] (fun e => (1-2*e)^6) := by
  let f (t : ℝ) :=
    (1/(3*(Real.sqrt (1-2*t/3) + Real.sqrt (1-t))))^2 +
    2*(1/(6*(Real.sqrt (1-2*t/3) + Real.sqrt (1-t/2))))^2
  have df : DifferentiableAt ℝ f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have f0 : f 0 = 1/24 := by norm_num [f]
  have fe (e : ℝ) : f ((1-2*e)^2) = squareFactor e := by
    unfold f squareFactor C
    rw [show 1-2*(1-2*e)^2/3 = S e/3 by unfold S; ring]
  have h : Tendsto (fun e : ℝ => (1-2*e)^2) (𝓝[<] (1/2:ℝ)) (𝓝 0) := by
    have c : ContinuousAt (fun e : ℝ => (1-2*e)^2) (1/2) := by fun_prop
    simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1/2:ℝ)))
  apply ((isBigO_refl (fun e : ℝ => (1-2*e)^4) _).mul
    (df.isBigO_sub.comp_tendsto h)).congr'
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with e u l
    simp only [Function.comp_apply,fe,f0,square_identity (le_of_lt l) (le_of_lt u)]
    ring
  · filter_upwards with e
    simp only [Function.comp_apply]
    ring

end
end Birrell.Decode
