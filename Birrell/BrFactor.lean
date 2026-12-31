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

/-- Half the sum and half the difference of the two radial coordinates. -/
def rad3 (p : Triple) := Real.sqrt (wtC p)/Real.sqrt 3
def mid3 (p : Triple) := (p.2.1+rad3 p)/2
def off3 (p : Triple) := (p.2.1-rad3 p)/2

theorem radial_coordinates (p : Triple) :
    p.2.1=mid3 p+off3 p ∧ rad3 p=mid3 p-off3 p ∧
    p.2.2^2=(mid3 p-off3 p)^2-p.1^2/3 := by
  have e : rad3 p = mid3 p-off3 p := by unfold mid3 off3;ring
  refine ⟨by unfold mid3 off3;ring,e,?_⟩
  rw [← e,rad3,div_pow,Real.sq_sqrt (show 0 ≤ wtC p by unfold wtC;positivity),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold wtC;ring

theorem mean_mid (p : Triple) : costFor .mean p = (1-Real.sqrt 3*mid3 p)/2 := by
  have eq : wtRad p 0 = wtC p := by simp [wtRad,wtC]
  change wtCost p 0 = _
  rw [wtCost,eq,wtK,mid3,rad3]
  field_simp
  ring

theorem weight_linear (p : Triple) :
    wtK p*Real.sqrt (wtC p)-wtB p = 2*p.1*(1+p.1)+6*off3 p*rad3 p := by
  have r : Real.sqrt (wtC p) = Real.sqrt 3 * rad3 p := by
    rw [rad3,mul_div_cancel₀ _ (by positivity)]
  have h := radial_coordinates p
  rw [r,wtK,wtB,← mul_assoc,mul_right_comm _ _ (Real.sqrt 3),← sq,Real.sq_sqrt (by norm_num),
    h.2.2,h.1,h.2.1]
  ring

def capDen (p : Triple) := wtA p*Real.sqrt (wtC p)-wtK p*wtB p + wtGap p*wtS p

theorem cap_rationalized {p : Triple} (g : 0 < wtGap p) (d : 0 < wtDisc p) :
    4*(costFor .cap p-costFor .mean p)*capDen p = (2*p.1*(1+p.1)+6*off3 p*rad3 p)^2 := by
  have a := (wtA_pos g).ne'
  have f : 4*(costFor .cap p-costFor .mean p)*wtA p =
      wtA p*Real.sqrt (wtC p)-wtK p*wtB p-wtGap p*wtS p := by
    change 4*(wtCost p (tauHat p)-wtCost p 0)*_ = _
    rw [wtCost,wtCost,wt_at_hat g d,show wtRad p 0=wtC p by simp [wtRad,wtC],
      tauHat,wtGap]
    field_simp;ring
  have e : wtGap p * wtS p^2 = wtA p*wtC p - (wtB p)^2 := by
    rw [wtS,Real.sq_sqrt (div_pos d g).le,mul_div_cancel₀ _ g.ne'];rfl
  have r := Real.sq_sqrt (show 0 ≤ wtC p by unfold wtC;positivity)
  rw [← weight_linear]
  apply mul_right_cancel₀ a
  rw [mul_right_comm _ (capDen p),f,capDen]
  unfold wtGap at *
  linear_combination -(wtA p-wtK p^2)*e + wtA p*(wtA p-wtK p^2)*r

def kFirst (p : Triple) := 8*p.1/3 + 2*(p.2.2^2-p.1^2+3*p.2.1^2)
def aPair (p : Triple) := 1-3*mid3 p^2+p.1^2-3*off3 p^2

theorem moment_coordinates (p : Triple) :
    biasC p = 2 - 2*mid3 p^2 - 2*p.1^2/3 - 2*off3 p^2 ∧
    biasK p = kFirst p*p.1 + 8*mid3 p*off3 p ∧
    biasA p = aPair p^2 - (2*p.1+6*mid3 p*off3 p)^2 := by
  obtain ⟨e,_,r⟩ := radial_coordinates p
  simp only [biasC,biasK,biasA,kFirst,aPair,e,r]
  constructor
  · ring
  constructor <;> ring

theorem mean_square {p : Triple} (lo : 0 ≤ costFor .mean p) (hi : costFor .mean p ≤ 1/2) :
    (2*C (costFor .mean p))^2=4-8*mid3 p^2 := by
  rw [mul_pow,C_sq lo hi,S,mean_mid]
  linear_combination -8/3*mid3 p^2*Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

def pairFactor (p : Triple) := (2*C (costFor .mean p))^2 - biasC p+2*aPair p
def meanDen (p : Triple) := 4*(2*C (costFor .mean p)+biasP p)*
    ((2*C (costFor .mean p))^2+biasP p^2-2*biasC p)
def meanNumer (p : Triple) (x y : ℝ) :=
  (-4*x^2/3+8*y^2)*pairFactor p + 4*(2*x+6*mid3 p*y)^2 -
    (kFirst p*x+8*mid3 p*y)^2/(biasP p)^2

theorem mean_rationalized {p : Triple} (lo : 0 ≤ costFor .mean p)
    (hi : costFor .mean p ≤ 1/2) (nz : biasP p ≠ 0)
    (poly : biasP p ^ 2 * ((biasP p ^ 2 - biasC p) ^ 2 - 4 * biasA p) = biasK p ^ 2) :
    (R (costFor .mean p)-score3 p)*meanDen p = meanNumer p p.1 (off3 p) := by
  have b : score3 p = 1/2+biasP p/4 := by unfold score3 gram3 biasP;ring
  have k : biasK p ^ 2/(biasP p)^2 = (biasP p ^ 2 - biasC p) ^ 2 - 4 * biasA p := by
    rw [← poly,mul_div_cancel_left₀ _ (pow_ne_zero _ nz)]
  obtain ⟨c,l,r⟩ := moment_coordinates p
  have e : (2*C (costFor .mean p))^2 - biasC p - 2*aPair p =
      -4*p.1^2/3+8*off3 p^2 := by rw [mean_square lo hi,c,aPair];ring
  rw [R,b,meanDen,meanNumer,← l,k,← e,pairFactor,r]
  ring

end
end Birrell.Decode
