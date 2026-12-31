module

public import Birrell.ExBase


/-! Scalar optimization of the weighted leakage for the cyclic family.
The variable z is the ordered triple (x,y,r) in the paper. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section
local notation "Param" => ℝ × ℝ × ℝ

def wtA (z : Param) : ℝ := (z.1+2)^2-9*z.2.2^2
def wtB (z : Param) : ℝ := -z.1*(z.1+2)+3*z.2.2^2
def wtC (z : Param) : ℝ := z.1^2+3*z.2.2^2
def wtK (z : Param) : ℝ := Real.sqrt 3*z.2.1
def wtDisc (z : Param) := wtA z*wtC z-(wtB z)^2
def wtGap (z : Param) := wtA z-(wtK z)^2
def wtS (z : Param) := Real.sqrt (wtDisc z / wtGap z)
def tauHat (z : Param) : ℝ := (wtK z * wtS z - wtB z) / wtA z

def wtRad (z : Param) (t : ℝ) : ℝ :=
  ((1-t)*z.1-2*t)^2+3*z.2.2^2*(1-t)*(1+3*t)

def wtCost (z : Param) (t : ℝ) : ℝ :=
  (2-(1-t)*wtK z-Real.sqrt (wtRad z t))/4

def contact : Param := (0,1/2,1/2)

theorem wtA_pos {z : Param} (g : 0 < wtGap z) : 0 < wtA z := by
  unfold wtGap at g
  nlinarith [sq_nonneg (wtK z)]

theorem wt_square {z : Param} (g : 0 < wtGap z) (d : 0 < wtDisc z) (t : ℝ) :
    wtRad z t = (wtS z + wtK z * (t-tauHat z))^2 + wtGap z * (t-tauHat z)^2 := by
  have h : wtA z * tauHat z = wtK z * wtS z - wtB z := by
    unfold tauHat
    field_simp [(wtA_pos g).ne']
  have k : wtGap z * wtS z ^ 2 = wtDisc z := by
    rw [wtS,Real.sq_sqrt (div_pos d g).le,mul_div_cancel₀ _ g.ne']
  have r : wtRad z t = wtA z*t^2 + 2*wtB z*t + wtC z := by
    unfold wtRad wtA wtB wtC
    ring
  rw [r]
  apply mul_left_cancel₀ (wtA_pos g).ne'
  unfold wtDisc wtGap at *
  linear_combination (2*wtA z*t - wtA z*tauHat z + wtB z + wtK z * wtS z)*h - k

theorem wt_at_hat {z : Param} (g : 0 < wtGap z) (d : 0 < wtDisc z) :
    Real.sqrt (wtRad z (tauHat z)) = wtS z := by
  rw [wt_square g d,sub_self,mul_zero,add_zero,zero_pow (by decide : 2≠0),
    mul_zero,add_zero,Real.sqrt_sq (show 0 ≤ wtS z from Real.sqrt_nonneg _)]

theorem wt_strict {z : Param} (g : 0 < wtGap z) (d : 0 < wtDisc z)
    {t : ℝ} (ht : t ≠ tauHat z) : wtCost z t < wtCost z (tauHat z) := by
  have p : 0 < wtGap z * (t-tauHat z)^2 := mul_pos g (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
  have q : wtS z + wtK z * (t-tauHat z) < Real.sqrt (wtRad z t) := by
    rw [wt_square g d]
    exact lt_of_le_of_lt (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ p))
  unfold wtCost
  rw [wt_at_hat g d]
  linarith

theorem tauHat_zero {y : ℝ} (hy : 0 < y) (g : 0 < wtGap (0,y,y)) :
    tauHat (0,y,y) = 0 := by
  have f : (wtK (0,y,y))^2 = 3*y^2 := by
    simp [wtK,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h : wtDisc (0,y,y) / wtGap (0,y,y) = wtK (0,y,y)^2 := by
    apply (div_eq_iff g.ne').2
    unfold wtDisc wtGap
    rw [f]
    simp [wtA,wtB,wtC]
    ring
  rw [tauHat,wtS,h,Real.sqrt_sq (show 0 ≤ wtK (0,y,y) by simp only [wtK]; positivity),← sq,f]
  simp [wtB]


theorem wt_contact : 0 < wtGap contact ∧ 0 < wtDisc contact ∧ tauHat contact = 0 := by
  have hg : 0 < wtGap contact := by
    norm_num [contact,wtGap,wtA,wtK,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact ⟨hg,by norm_num [wtDisc,contact,wtA,wtB,wtC],tauHat_zero (by norm_num) hg⟩

theorem tauHat_cont {z : Param} (g : 0 < wtGap z) : ContinuousAt tauHat z := by
  have a : Continuous wtA := by unfold wtA; fun_prop
  have b : Continuous wtB := by unfold wtB; fun_prop
  have c : Continuous wtC := by unfold wtC; fun_prop
  have k : Continuous wtK := by unfold wtK; fun_prop
  have u : Continuous wtGap := a.sub (k.pow 2)
  have v : Continuous wtDisc := (a.mul c).sub (b.pow 2)
  have s : ContinuousAt wtS z := (v.continuousAt.div u.continuousAt g.ne').sqrt
  exact ((k.continuousAt.mul s).sub b.continuousAt).div a.continuousAt (wtA_pos g).ne'

theorem cap_weight_optimum :
    ∀ᶠ z in 𝓝 contact, -1/3 < tauHat z ∧ tauHat z < 1 ∧
      ∀ t : ℝ, t ≠ tauHat z → wtCost z t < wtCost z (tauHat z) := by
  obtain ⟨g,d,w⟩ := wt_contact
  have a : Continuous wtGap := by unfold wtGap wtK wtA; fun_prop
  have b : Continuous wtDisc := by unfold wtDisc wtA wtB wtC; fun_prop
  have l := (tauHat_cont g).eventually (Ioi_mem_nhds (show -1/3 < tauHat contact by rw [w];norm_num))
  have r := (tauHat_cont g).eventually (Iio_mem_nhds (show tauHat contact < 1 by rw [w];norm_num))
  filter_upwards [l,r,a.continuousAt.eventually (Ioi_mem_nhds g),b.continuousAt.eventually (Ioi_mem_nhds d)]
    with z zl zr zg zd
  exact ⟨zl,zr,fun _ h => wt_strict zg zd h⟩

end
end Birrell.Decode
