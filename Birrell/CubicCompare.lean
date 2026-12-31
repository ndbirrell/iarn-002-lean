module

public import Birrell.BrOptimal
public import Birrell.BrRelative

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-! Uniform estimates for the two cyclic points used in the
comparison. Neither point is defined by extending the penalty to
infinity. The bounds use only the ratio γ/(1+γ) ≤ 1. -/

theorem binary_nonneg (v : Budget) (x y : ℝ) : 0 ≤ binaryForm v x y := by
  linarith [binary_control v x y,sq_nonneg x,sq_nonneg y]

theorem fraction_le_one {γ : ℝ} (hg : 0 < γ) : γ/(1+γ) ≤ 1 :=
  (div_le_iff₀ (by positivity : 0 < 1+γ)).mpr (by linarith)

/-- The coordinate size can be read off the coercive binary form.
The generous numerical constant absorbs the earlier uniform upper bound. -/
theorem quadratic_size {v : Budget} {δ x y : ℝ} (hd : 0 < δ)
    (le : binaryForm v x y ≤ 48000000 * δ^2) :
    ‖(x,y,δ)‖ ≤ 40000*δ := by
  have b := binary_control v x y
  have g (u : ℝ) (h : u^2 ≤ x^2+y^2) : ‖u‖ ≤ 40000*δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.norm_eq_abs,sq_abs]
    nlinarith only [b,h,le,sq_nonneg δ]
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le (g x (le_add_of_nonneg_right (sq_nonneg y)))
    (max_le (g y (le_add_of_nonneg_left (sq_nonneg x)))
      (by rw [Real.norm_eq_abs,abs_of_pos hd];linarith))

theorem comparison_size (v : Budget) {δ γ ε : ℝ} (hg : 0 < γ)
    (hd : 0 < δ) (he : 0 ≤ ε) (hu : ε ≤ 1) :
    let y := branchY v γ (δ*(1+ε))
    let x := -shift v*y
    ‖(x,y,δ)‖ ≤ 40000*δ := by
  let y := branchY v γ (δ*(1+ε))
  let x := -shift v*y
  have q : localForm v γ (δ*(1+ε)) x y = gapCoeff v γ * (δ*(1+ε))^2 :=
    (form_minimum v hg (show 0 ≤ δ*(1+ε) by positivity)).1
  have c : gapCoeff v γ ≤ 4 := by
    linarith only [(coeff_scale v hg).2, fraction_le_one hg]
  have u : (δ*(1+ε))^2 ≤ (2*δ)^2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  apply quadratic_size (v:=v) hd
  change binaryForm v x y ≤ _
  calc
    _ ≤ localForm v γ (δ*(1+ε)) x y := le_add_of_nonneg_right (by positivity)
    _ = _ := q
    _ ≤ 4*(2*δ)^2 := mul_le_mul c u (by positivity) (by norm_num)
    _ ≤ _ := by nlinarith [sq_nonneg δ]

theorem gap_at_point (v : Budget) (p : Triple) (γ : ℝ) :
    R (costFor v p) - profit γ p =
    (R (costFor v p)-score3 p) + γ/3*(max (amplitude p.1 p.2.1) 0)^2 := by
  unfold profit penalty3 cyclicLoss
  ring

theorem optimizer_size {v : Budget} {p : Triple} {δ γ K : ℝ}
    (hd : 0 < δ) (small : δ < 1/216) (he : δ < critical) (hg : 0 < γ)
    (hc : costFor v p = critical-δ)
    (opt : optimizedGap v (critical-δ) γ = R (critical-δ) - profit γ p)
    (hk : K*‖p-contact‖ ≤ 1/2)
    (hb : |R (costFor v p) - score3 p - binaryForm v p.1 (off3 p)| ≤
        K*‖p-contact‖*binaryForm v p.1 (off3 p)) :
    ‖(p.1,off3 p,critical-costFor v p)‖ ≤ 40000*δ := by
  have u := (uniform_order v (e:=critical-δ) (sub_nonneg.mpr he.le)
    (by linarith) (by linarith) hg).2
  rw [sub_sub_cancel,opt,← hc,gap_at_point] at u
  have a : 0 ≤ γ/3*(max (amplitude p.1 p.2.1) 0)^2 := by positivity
  have l := mul_le_mul_of_nonneg_right hk (binary_nonneg v p.1 (off3 p))
  have b := mul_le_mul_of_nonneg_right (fraction_le_one hg) (sq_nonneg δ)
  rw [hc,sub_sub_cancel]
  apply quadratic_size (v:=v) hd
  linarith only [u,a,l,b,(abs_le.mp hb).1]

end
end Birrell.Decode
