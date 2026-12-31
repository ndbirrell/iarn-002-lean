module

public import Birrell.ExPath

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- A bound on both first differences and the central second difference. -/
structure Central (t k : ℝ) (f : ℝ → ℂ) : Prop where
  centre : ‖f 0‖ ≤ k
  plus : ‖f t - f 0‖ ≤ k*t
  minus : ‖f (-t) - f 0‖ ≤ k*t
  second : ‖f t + f (-t) - 2*f 0‖ ≤ k*t^2

namespace Central
variable {t k l : ℝ} {f g : ℝ → ℂ}

theorem const (ht : 0 ≤ t) {z : ℂ} (h : ‖z‖ ≤ k) :
    Central t k (fun _ => z) := by
  have hn := (norm_nonneg _).trans h
  constructor
  · exact h
  · simp;positivity
  · simp;positivity
  · rw [show z+z-2*z=0 by ring,norm_zero];positivity

theorem conj (h : Central t k f) : Central t k (fun r => star (f r)) := by
  constructor
  · simpa using h.centre
  · rw [← star_sub,norm_star];exact h.plus
  · rw [← star_sub,norm_star];exact h.minus
  · simpa [star_add,star_sub,star_mul,mul_comm] using
      (show ‖star (f t+f (-t)-2*f 0)‖ ≤ k*t^2 by rw [norm_star];exact h.second)

theorem product (ht : 0 ≤ t) (small : t ≤ 1)
    (h : Central t k f) (b : Central t l g) :
    Central t (4*k*l) (fun r => f r*g r) := by
  have hk := (norm_nonneg _).trans h.centre
  have hl := (norm_nonneg _).trans b.centre
  have step (r : ℝ) (a : ‖f r-f 0‖ ≤ k*t) (d : ‖g r-g 0‖ ≤ l*t) :
      ‖f r*g r-f 0*g 0‖ ≤ 4*k*l*t := by
    have c : ‖g r‖ ≤ 2*l := by
      linarith [norm_sub_norm_le (g r) (g 0),b.centre,mul_le_mul_of_nonneg_left small hl]
    rw [show f r*g r-f 0*g 0=(f r-f 0)*g r+f 0*(g r-g 0) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    linarith [mul_le_mul a c (norm_nonneg _) (by positivity),
      mul_le_mul h.centre d (norm_nonneg _) hk,show 0 ≤ k*l*t by positivity]
  refine ⟨?_,step _ h.plus b.plus,step _ h.minus b.minus,?_⟩
  · rw [norm_mul]
    linarith [mul_le_mul h.centre b.centre (norm_nonneg _) hk,mul_nonneg hk hl]
  rw [show f t*g t+f (-t)*g (-t)-2*(f 0*g 0) =
    (f t-f 0)*(g t-g 0)+(f (-t)-f 0)*(g (-t)-g 0)+
    ((f t+f (-t)-2*f 0)*g 0+f 0*(g t+g (-t)-2*g 0)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [norm_mul]
  linarith only [mul_le_mul h.plus b.plus (norm_nonneg _) (by positivity),
    mul_le_mul h.minus b.minus (norm_nonneg _) (by positivity),
    mul_le_mul h.second b.centre (norm_nonneg _) (by positivity),
    mul_le_mul h.centre b.second (norm_nonneg _) hk]

theorem root {x : ℝ} (hx : 1/2 ≤ x) (ht : 0 ≤ t) (hu : t ≤ 1/8)
    (c : ℂ) (hc : ‖c*↑(Real.sqrt x)‖ ≤ 1) :
    Central t 16 (fun r => c*↑(Real.sqrt (x+r))) := by
  let a := Real.sqrt (x+t)
  let b := Real.sqrt (x-t)
  let d := Real.sqrt x
  have hd : 1/2 ≤ d := Real.le_sqrt_of_sq_le (by linarith)
  have ha : d ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hb : b ≤ d := Real.sqrt_le_sqrt (by linarith)
  have bb : 1/2 ≤ b := Real.le_sqrt_of_sq_le (by linarith)
  have sa : a^2=x+t := Real.sq_sqrt (by linarith)
  have sb : b^2=x-t := Real.sq_sqrt (by linarith)
  have sd : d^2=x := Real.sq_sqrt (by linarith)
  have ap : a-d ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a+d-1 by linarith)]
  have bm : d-b ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ d+b-1 by linarith)]
  have diff : |a+b-2*d| ≤ 2*t^2 := by
    have z : 2*d*(2*d-a-b)=(a-d)^2+(d-b)^2 := by nlinarith
    have pos : 0 ≤ 2*d-a-b := by
      by_contra! h
      nlinarith [sq_nonneg (a-d),sq_nonneg (d-b)]
    rw [abs_of_nonpos (by linarith)]
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr ha) ap 2,
      pow_le_pow_left₀ (sub_nonneg.mpr hb) bm 2]
  have nc : ‖c‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hc
    change ‖c‖*d ≤ 1 at hc
    nlinarith [norm_nonneg c]
  constructor
  · rw [add_zero];exact hc.trans (by norm_num)
  · rw [add_zero,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha)]
    nlinarith [mul_le_mul nc ap (sub_nonneg.mpr ha) (by norm_num)]
  · rw [add_zero,← sub_eq_add_neg,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hb)]
    change ‖c‖ * -(b-d) ≤ _
    nlinarith [mul_le_mul nc bm (sub_nonneg.mpr hb) (by norm_num)]
  · rw [add_zero,← sub_eq_add_neg]
    change ‖c*(a:ℂ)+c*(b:ℂ)-2*(c*(d:ℂ))‖ ≤ _
    rw [show c*(a:ℂ)+c*(b:ℂ)-2*(c*(d:ℂ))=c*↑(a+b-2*d) by push_cast;ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [mul_le_mul nc diff (abs_nonneg _) (by norm_num)]

end Central

end
end Birrell.Decode
