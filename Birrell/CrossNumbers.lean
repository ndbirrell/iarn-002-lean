module

public import Birrell.CrossTest

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


set_option maxHeartbeats 1800000

def meanB : ℝ := 1.216616
def meanV : ℝ := 0.00779885
def meanU : ℝ := meanLink meanB (4*0.0027490-meanV)
def capB : ℝ := 1.220155
def capV : ℝ := 0.00697866
def capU : ℝ := capLink capB (3*0.0027810-capV) 0.0027810

theorem mean_test : Test meanB meanV meanU 1.345639297 ∧
    0 < biasC (point meanB meanV meanU) := by
  have r : meanU^2/3 = 0.4031797893079075 := by
    rw [meanU,meanLink,Real.sq_sqrt] <;> norm_num [meanB,meanV]
  refine ⟨check_test (cl:=1.32466722095) (al:=0.0000979938201)
    (kl:= -0.00802449223) ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals try rw [(coefficients _ _ _).1]
  all_goals norm_num [r,coeffC,coeffA,coeffK,meanB,meanV]

theorem cap_radius : 0.40370337051307 ≤ capU^2/3 ∧ capU^2/3 ≤ 0.40370337051308 := by
  let a : ℝ := (capB-(3*0.0027810-capV))*(1-0.0027810)
  let b : ℝ := (3*0.0027810-capV)*0.0027810
  have pa : 0 ≤ a := by norm_num [a,capB,capV]
  have pb : 0 ≤ b := by norm_num [b,capV]
  have lo : 0.002147442932428 ≤ Real.sqrt (a*b) := by
    apply Real.le_sqrt (by norm_num) (mul_nonneg pa pb) |>.mpr
    norm_num [a,b,capB,capV]
  have hi : Real.sqrt (a*b) ≤ 0.002147442932429 := by
    apply Real.sqrt_le_iff.mpr; norm_num [a,b,capB,capV]
  have eq : capU^2 = a+b-2*Real.sqrt (a*b) := by
    change (Real.sqrt a-Real.sqrt b)^2 = _
    rw [Real.sqrt_mul pa,sub_sq,Real.sq_sqrt pa,Real.sq_sqrt pb]
    ring
  rw [eq]
  norm_num [a,b,capB,capV] at lo hi ⊢
  constructor <;> linarith

theorem cap_test : Test capB capV capU 1.346018105 ∧
    0 < biasC (point capB capV capU) := by
  obtain ⟨l,r⟩ := cap_radius
  refine ⟨check_test (cl:=1.32431629861) (al:=0.0001119054531)
    (kl:= -0.00560579638) ?_ ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals try rw [(coefficients _ _ _).1]
  all_goals norm_num [coeffC,coeffA,coeffK,capB,capV] at *
  all_goals linarith

theorem target_decimal : 0.78867510 < R 0 ∧ R 0 < 0.78867513460 := by
  have l : (0.57735026 : ℝ) < Real.sqrt (S 0/3) :=
    Real.lt_sqrt_of_sq_lt (by norm_num [S])
  have h : Real.sqrt (S 0/3) < 0.57735026919 := by
    rw [Real.sqrt_lt] <;> norm_num [S]
  unfold R C
  constructor <;> linarith

end
end Birrell.Decode.Cross
