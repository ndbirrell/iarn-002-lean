module

public import Birrell.CrossCheck
public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {B V U h w x y : ℝ}

theorem positive_scale : 0 < (scale:ℝ) := by norm_num [scale]
theorem cap_number : (lowCap:ℝ)=(scale:ℝ)*0.0027809 := by norm_num [lowCap,scale]
theorem mean_number : (lowMean:ℝ)=(scale:ℝ)*0.0027489 := by norm_num [lowMean,scale]

private theorem scaled_sqrt (b c : ℝ) :
    Real.sqrt ((scale*b)*(scale*c)) = scale*Real.sqrt (b*c) := by
  rw [show (scale*b)*(scale*c)=(scale:ℝ)^2*(b*c) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq positive_scale.le]

/-- Scaling the geometric mean at the mean-cost link. -/
theorem mean_check (py : 0 < y) (hu : meanLink B h ≤ U)
    (hcheck : x ≤ y * Real.sqrt ((scale*B-scale*h)*((scale:ℝ)-scale*h))) :
    x ≤ y * (scale*U) := by
  rw [← mul_sub,show (scale:ℝ)-scale*h=scale*(1-h) by ring,scaled_sqrt] at hcheck
  exact hcheck.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu positive_scale.le) py.le)

private theorem upper_sqrt {e l r : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (w : ℝ) :
    2*w*r*Real.sqrt (l*e) ≤ e*w^2 + l*r^2 := by
  rw [Real.sqrt_mul hl]
  have p := sq_nonneg (w*Real.sqrt e - r*Real.sqrt l)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt he,Real.sq_sqrt hl] at p
  linarith only [p]

/-- A rational tangent to the concave square root, valid also when
the available exterior mass of the constant mode is zero. -/
theorem cap_check (py : 0 < y) (pw : 0 < w) (hv : V ≤ 3*0.0027809)
    (hu : capLink B (3*0.0027809-V) 0.0027809 ≤ U)
    (hc : let z := 2*w*(unitD:ℝ)
          x*z + y*((lowCap:ℝ)*w^2+(3*(lowCap:ℝ)-scale*V)*(unitD:ℝ)^2) ≤
          y*z*Real.sqrt ((scale*B+scale*V-3*(lowCap:ℝ))*((scale:ℝ)-lowCap))) :
    x ≤ y * (scale*U) := by
  let z := 2*w*(unitD:ℝ)
  have unit : 0 < (unitD:ℝ) := by norm_num [unitD]
  have pz : 0 < z := by unfold z; positivity
  have sy := mul_pos py positive_scale
  have w1 := upper_sqrt (r:=(unitD:ℝ)) (by norm_num : (0:ℝ) ≤ 0.0027809)
    (sub_nonneg.mpr hv) w
  have w2 := mul_le_mul_of_nonneg_left w1 sy.le
  have w3 := mul_le_mul_of_nonneg_left hu (mul_pos sy pz).le
  unfold capLink at w3
  dsimp only at hc
  rw [cap_number, show scale*B+scale*V-3*((scale:ℝ)*0.0027809)=
    (scale:ℝ)*(B-(3*0.0027809-V)) by ring,
    show (scale:ℝ)-scale*0.0027809 = scale*(1-0.0027809:ℝ) by ring,scaled_sqrt] at hc
  apply le_of_mul_le_mul_right _ pz
  unfold z at *
  linarith only [hc,w2,w3]

end
end Birrell.Decode.Cross
