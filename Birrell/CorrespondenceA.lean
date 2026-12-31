module

public import Birrell.DecodeLemma

/-! Independent algebra checks for the correspondence review of Paper 1,
Appendix A. The proof of Lemma 1 does not import this module. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Review
open Matrix
noncomputable section

/-- Complete the square for every shift, with u the lower-plane trace.
The main proof evaluates the right-hand side at z = (1-2q)u/2. -/
theorem complete_shift {q u : ℝ} (l : 0 < q) (r : q ≤ 1/2)
    (B : M 4 4) (ht : B.trace = 0) (hu : (B 2 2).re + (B 3 3).re = u) (z : ℝ) :
    q*(1-q)*shiftCost (tau q) B z =
      (2*z-(1-2*q)*u)^2 - (1-2*q)^2*u^2 := by
  have h := congrArg Complex.re ht
  simp only [Matrix.trace, diag_apply, Fin.sum_univ_four, Complex.add_re, Complex.zero_re] at h
  have h0 : (B 0 0).re = -u - (B 1 1).re := by linarith
  have h2 : (B 2 2).re = u - (B 3 3).re := by linarith
  have p : 0 < 1-q := by linarith
  simp [shiftCost, Fin.sum_univ_four, tau, spec, h0, h2]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
/-- Keep all terms of the printed slack identity, including the two
nonnegative terms dropped to obtain the inequality in variance_slack. -/
theorem full_slack {q : ℝ} (a b : ℝ) (t : Fin 4 → ℝ) (ht : ∑ i, t i = 4*q) :
    q*a^2+(1-q)*b^2 - (1-2*q)^2*((∑ i, (t i-q)^2)/4) =
      (∑ i, hiSlack q a b (t i) * loSlack q a b (t i))/4 +
      4*a^2*b^2 + (a-b)^2*((∑ i, t i*(1-t i))/4) := by
  simp only [Fin.sum_univ_four] at ht ⊢
  have h : t 3 = 4*q-(t 0+t 1+t 2) := by linarith
  rw [h]
  unfold hiSlack loSlack
  ring

/-- Strict positivity in the nonuniform case follows from the weighted
Cauchy inequality even though the main proof avoids division by B. -/
theorem moment_positive {A B χ : ℝ} (ha : 0 < A) (hc : 0 ≤ χ)
    (h : A^2 ≤ χ*B) : 0 < B := by
  by_contra! hb
  exact (not_lt_of_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hc hb))) (sq_pos_of_pos ha)

/-- Two polynomial remainders in the small-q comparison. -/
theorem split_remainders (a b d m : ℝ) :
    10*((-a^2+19*b^2/5)-((a^2+b^2)/2-3*(a-b)^2)) = 15*(a-2*b)^2+3*b^2 ∧
    d^2*m/2+4*m^2 - (16*d^2+2*m)*m/32 = 63*m^2/16 := by
  constructor <;> ring

/-- The maximum in the printed determinant-loss estimate. In its application
x = a²/p² and y = b²/q² with q positive. -/
theorem determinant_max {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 1 - Real.sqrt ((1-x)*(1-y)) ∧
    1 - Real.sqrt ((1-x)*(1-y)) ≤ max x y := by
  have hn := sub_nonneg.mpr (max_le hx.2 hy.2)
  have lo : (1-max x y)^2 ≤ (1-x)*(1-y) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left (le_max_left _ _) _)
      (sub_le_sub_left (le_max_right _ _) _) hn (sub_nonneg.mpr hx.2)
  have hi : (1-x)*(1-y) ≤ 1*1 :=
    mul_le_mul (sub_le_self _ hx.1) (sub_le_self _ hy.1) (sub_nonneg.mpr hy.2) zero_le_one
  have u := Real.sqrt_le_sqrt lo
  rw [Real.sqrt_sq hn] at u
  have v := Real.sqrt_le_sqrt hi
  rw [one_mul, Real.sqrt_one] at v
  exact ⟨sub_nonneg.mpr v, by linarith only [u]⟩

/-- The sharper intermediate factor in the paper. The main proof uses 3. -/
theorem sharp_pair_factor (a b : ℝ) :
    2*(a+b) ≤ 2*Real.sqrt 2*Real.sqrt (a^2+b^2) ∧ 8+2*Real.sqrt 2 < 11 := by
  have h := Real.sqrt_le_sqrt (show (a+b)^2 ≤ 2*(a^2+b^2) by nlinarith [sq_nonneg (a-b)])
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  constructor
  · linarith only [h, le_abs_self (a+b)]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end
end Birrell.Decode.Review
