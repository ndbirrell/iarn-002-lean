module

public import Birrell.CurvBranch

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology Triple
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Sq" => M 4 4

/-- With a largest mode near the triangle threshold choose its phase
and the phase of the last mode, fixing the middle one on the real axis. -/
theorem loss_phases {a b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hab : b ≤ a) (hac : c ≤ a) :
    ∃ u q v : ℂ, star u*u=↑(a^2) ∧ star q*q=↑(b^2) ∧ star v*v=↑(c^2) ∧
      u+q+v=↑(max (a-b-c) 0) := by
  have re (t : ℝ) : star (t:ℂ) * (t:ℂ) = ↑(t^2) := by simp [pow_two]
  by_cases h : 0 ≤ a-b-c
  · refine ⟨a,-(b:ℂ),-(c:ℂ),re a,by simpa using re b,by simpa using re c,?_⟩
    rw [max_eq_left h]
    push_cast
    ring
  let x := (a^2+b^2-c^2)/(2*b)
  have e : 2*b*x=a^2+b^2-c^2 := by unfold x;field_simp
  have le : x ≤ a := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr hab) hc |>.mpr (show a-b ≤ c by linarith)]
  have nn : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*b by positivity)
    nlinarith
  let y := Real.sqrt (a^2-x^2)
  have ey : y^2=a^2-x^2 := Real.sq_sqrt (by nlinarith)
  have pair (r s : ℝ) :
      star ((r:ℂ)+s*Complex.I)*((r:ℂ)+s*Complex.I)=↑(r^2+s^2) := by
    simp only [star_add,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    linear_combination -(s:ℂ)^2 * Complex.I_sq
  refine ⟨(x:ℂ)+y*Complex.I,-(b:ℂ),((b-x:ℝ):ℂ)+↑(-y)*Complex.I,
    (pair x y).trans (by rw [ey]; ring),by simpa using re b,?_,?_⟩
  · rw [pair,show (b-x)^2+(-y)^2=c^2 by linarith]
  · rw [max_eq_right (le_of_not_ge h)]
    push_cast
    ring

end
end Birrell.Decode
