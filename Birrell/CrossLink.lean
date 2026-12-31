module

public import Birrell.BrChoice

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


def point (B V U : ℝ) : Triple :=
  ((B-1)/2,(3-B-2*V)/(2*Real.sqrt 3),U/Real.sqrt 3)

def meanLink (B h : ℝ) := Real.sqrt ((B-h)*(1-h))
def capLink (B l e : ℝ) := Real.sqrt ((B-l)*(1-e)) - Real.sqrt (l*e)

variable {B V U h l e : ℝ}

theorem modes (B V U : ℝ) :
    let p := point B V U
    1-p.1+Real.sqrt 3*p.2.1 = 3-B-V ∧ 1+2*p.1=B ∧
    1-p.1-Real.sqrt 3*p.2.1=V ∧ Real.sqrt 3*p.2.2 = U := by
  have n : Real.sqrt 3 ≠ 0 := by positivity
  simp only [point]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- Orthogonal rows of the coupled two-mode block. The second row is outside
the plane. Its fourth column has squared length h(B-h)/(B+1-2h). -/
theorem mean_pair (h0 : 0 ≤ h) (hb : h < B) (hh : h < 1) :
    ∃ s t u v : ℝ, s^2+t^2=B ∧ u^2+v^2=1 ∧ s*u+t*v=meanLink B h ∧
      t^2+v^2=h ∧ v^2=h*(B-h)/(B+1-2*h) := by
  let m := B+1-2*h
  have mp : 0 < m := by unfold m; linarith
  have a : 0 < B-h := by linarith
  have b : 0 < 1-h := by linarith
  have c : 0 < B+1-h := by linarith
  let x := Real.sqrt (B-h)
  let y := Real.sqrt (1-h)
  let z := Real.sqrt ((B+1-h)/m)
  let w := Real.sqrt (h/m)
  have hx : x^2=B-h := Real.sq_sqrt a.le
  have hy : y^2=1-h := Real.sq_sqrt b.le
  have hz : z^2=(B+1-h)/m := Real.sq_sqrt (by positivity)
  have hw : w^2=h/m := Real.sq_sqrt (by positivity)
  refine ⟨x*z,y*w,y*z,-x*w,?_,?_,?_,?_,?_⟩
  · rw [mul_pow,mul_pow,hx,hy,hz,hw]; field_simp; unfold m; ring
  · rw [mul_pow,mul_pow,neg_sq,hx,hy,hz,hw]; field_simp; unfold m; ring
  · have zw : z^2-w^2=1 := by rw [hz,hw]; field_simp; unfold m; ring
    rw [meanLink,Real.sqrt_mul a.le]
    change _ = x*y
    linear_combination x*y*zw
  · rw [mul_pow,mul_pow,neg_sq,hx,hy,hw]; field_simp; unfold m; ring
  · rw [mul_pow,neg_sq,hx,hw]
    change _ = _ / m
    ring

theorem cap_pair (hl : 0 ≤ l) (hb : l ≤ B) (he : 0 ≤ e) (hu : e ≤ 1) :
    ∃ s t u v : ℝ, s^2+t^2=B ∧ u^2+v^2=1 ∧ s*u+t*v=capLink B l e ∧
      t^2=l ∧ v^2=e := by
  refine ⟨Real.sqrt (B-l),Real.sqrt l,Real.sqrt (1-e),-Real.sqrt e,?_,?_,?_,
    Real.sq_sqrt hl, by rw [neg_sq,Real.sq_sqrt he]⟩
  · rw [Real.sq_sqrt (sub_nonneg.mpr hb),Real.sq_sqrt hl]; ring
  · rw [neg_sq,Real.sq_sqrt he,Real.sq_sqrt (sub_nonneg.mpr hu)]; ring
  · rw [capLink,Real.sqrt_mul (sub_nonneg.mpr hb),Real.sqrt_mul hl]; ring

end
end Birrell.Decode.Cross
