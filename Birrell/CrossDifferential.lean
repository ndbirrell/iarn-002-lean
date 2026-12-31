module

public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


open Filter Topology

/-- Comparison for the *unsquared* positive root. This also proves
uniqueness when all three coefficients agree. The last parameter is k². -/
theorem root_compare {t u c d a b k l : ℝ}
    (_pt : 0 < t) (pu : 0 < u) (pk : 0 ≤ k)
    (hc : c ≤ d) (ha : a ≤ b) (hk : k ≤ l)
    (ft : t = c + Real.sqrt (4*a+k/t))
    (fu : u = d + Real.sqrt (4*b+l/u)) : t ≤ u := by
  by_contra! h
  have q := div_le_div_of_nonneg_left pk pu h.le
  have v := div_le_div_of_nonneg_right hk pu.le
  have z := add_le_add hc (Real.sqrt_le_sqrt
    (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)) (q.trans v)))
  exact h.not_ge (ft.trans_le (z.trans_eq fu.symm))

/-- Implicit differentiation along a differentiable curve of positive
roots. This is the differential in Appendix C before substituting a
leakage link. The finite certificate does not need differentiation. -/
theorem root_differential {T c a k : ℝ → ℝ} {x dt dc da dk : ℝ}
    (ht : HasDerivAt T dt x) (hc : HasDerivAt c dc x)
    (ha : HasDerivAt a da x) (hk : HasDerivAt k dk x)
    (pt : 0 < T x) (pd : 0 < T x-c x)
    (eq : ∀ᶠ u in 𝓝 x, T u * ((T u-c u)^2-4*a u) = (k u)^2) :
    let d := T x-c x
    dt = (dc+(2*da+k x*dk/T x)/d)/(1+(k x)^2/(2*d*(T x)^2)) := by
  have z := ht.mul (((ht.sub hc).pow 2).sub (ha.const_mul 4))
  have g := z.unique ((hk.pow 2).congr_of_eventuallyEq eq)
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,
    Nat.reduceSub,pow_one] at g
  have h := eq.self_of_nhds
  dsimp only
  have den : 0 < 1+(k x)^2/(2*(T x-c x)*(T x)^2) := by positivity
  rw [eq_div_iff den.ne']
  field_simp
  linear_combination T x*g - dt*h

end
end Birrell.Decode.Cross
