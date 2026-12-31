module

public import Birrell.CrossLoss

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
noncomputable section

variable {A B V q p : ℝ}

/-- Lower bound for the penalty at either end of the retained range. -/
theorem large_penalty (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ V) (hs : A+B+V=3)
    (hl : 2.4 ≤ max A B) :
    0.0137 < (Real.sqrt 2.4 - Real.sqrt 1.2)^2/15 ∧
      (Real.sqrt 2.4 - Real.sqrt 1.2)^2/15 ≤ loss3 A B V / 5 := by
  have gap : 0.45374 < Real.sqrt 2.4 - Real.sqrt 1.2 := by
    have l : 1.54919 < Real.sqrt 2.4 := by rw [Real.lt_sqrt] <;> norm_num
    have u : Real.sqrt 1.2 < 1.09545 := by rw [Real.sqrt_lt] <;> norm_num
    linarith
  refine ⟨by nlinarith,?_⟩
  have small {x : ℝ} (hx : 0 ≤ x) (h : x+V ≤ 0.6) : Real.sqrt x + Real.sqrt V ≤ Real.sqrt 1.2 := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [h,Real.sq_sqrt hx,Real.sq_sqrt hv,sq_nonneg (Real.sqrt x - Real.sqrt V)]
  have diff : Real.sqrt 2.4 - Real.sqrt 1.2 ≤ |Real.sqrt A - Real.sqrt B| - Real.sqrt V := by
    rcases le_max_iff.mp hl with l|l
    · linarith only [Real.sqrt_le_sqrt l, small hb (by linarith), le_abs_self (Real.sqrt A-Real.sqrt B)]
    · linarith only [Real.sqrt_le_sqrt l, small ha (by linarith), neg_le_abs (Real.sqrt A-Real.sqrt B)]
  unfold loss3
  linarith only [pow_le_pow_left₀ (by linarith only [gap] : 0 ≤ Real.sqrt 2.4 - Real.sqrt 1.2)
    (diff.trans (le_max_left _ 0)) 2]


/-- Tangent to the binary ceiling at zero for an arbitrary feasible tuple. -/
theorem origin_line {z : Data} (hz : z ∈ feasible) :
    pureScore z.1 z.2.1 ≤ R 0 + 2/Real.sqrt 3 * paperCost J (letters4 z.1) := by
  have pc : paperCost J (letters4 z.1) = projectorCost J (z.1*z.1ᴴ) := by
    rw [paper_cost_eq,show meanState (letters4 z.1) = ∑ i, withPrior (letters4 z.1) i by
      rw [meanState,Finset.smul_sum];rfl,letters4_prior]
    exact congrArg (projectorCost J) (pure_mean z.1)
  have hh := (defect_zero (e:=0) le_rfl (by norm_num) hz).1
  rw [defect,slack,sub_zero, mul_zero, sub_zero] at hh
  have cp := C_pos (e:=0) le_rfl (by norm_num)
  have eq : C 0 * Real.sqrt 3 = 1 := by
    simp only [C,S,mul_zero,zero_mul,add_zero]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3)]
    norm_num
  have b : 2/Real.sqrt 3 = 8/(12*C 0) := by
    have s : Real.sqrt 3 = 3*C 0 := by
      have k : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination -(Real.sqrt 3)*eq + C 0*k
    rw [div_eq_div_iff (by positivity) (by positivity),s]
    ring
  rw [pc,b]
  field_simp
  linarith

theorem critical_cutoffs : 0.0669 < critical ∧ critical < 0.067 := by
  have s : 1.732 < Real.sqrt 3 := by rw [Real.lt_sqrt] <;> norm_num
  have t : Real.sqrt 3 < 1.7324 := by rw [Real.sqrt_lt] <;> norm_num
  unfold critical
  constructor <;> linarith

private theorem rough_line (hq : 0 ≤ q) (hp : p ≤ R 0 + 2/Real.sqrt 3 * q) :
    p < 0.7887 + 1.16*q := by
  have t : R 0 < 0.7887 := by
    have s : Real.sqrt (1/3) < 0.5774 := by rw [Real.sqrt_lt] <;> norm_num
    simp only [R,C,S,mul_zero,zero_mul,add_zero]
    linarith
  have s : 2/Real.sqrt 3 < 1.16 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3))]
    have l : 1.73 < Real.sqrt 3 := by rw [Real.lt_sqrt] <;> norm_num
    linarith
  linarith only [hp,t,mul_le_mul_of_nonneg_right s.le hq]

theorem mean_tail (hq : critical ≤ q) (hp : p ≤ R 0 + 2/Real.sqrt 3 * q) :
    p + 1.413396*(0.0027489-q) < 0.776 := by
  have h := rough_line (critical_range.1.le.trans hq) hp
  linarith only [h,critical_cutoffs.1,hq]

/-- Appendix C, the exclusion of extreme triple modes for each budget.
The first bound is affine in the mean leakage cost. The second uses the separate caps. -/
theorem large_bounds (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ V) (hs : A+B+V=3)
    (hl : 2.4 ≤ max A B) (hq : 0 ≤ q) (hp : p ≤ R 0 + 2/Real.sqrt 3 * q) :
    p - loss3 A B V / 5 + 1.413396*(0.0027489-q) < 0.779 ∧
      (q ≤ 0.0027809 → p - loss3 A B V / 5 < 0.779) := by
  have tail := large_penalty ha hb hv hs hl
  have l : 0.0137 < loss3 A B V / 5 := tail.1.trans_le tail.2
  have u := rough_line hq hp
  constructor
  · linarith only [l,u,hq]
  · intro he
    linarith only [l,u,he]

end
end Birrell.Decode.Cross
