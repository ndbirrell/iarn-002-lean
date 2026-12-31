module

public import Birrell.CrossCheck
public import Birrell.CrossLoss
public import Birrell.CrossForm
public import Birrell.CrossDualMat

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 2000000

/-- Three weighted squares give the loss estimate. No division by a mode
weight is required, so the inequality holds on the boundary as well. -/
private theorem weighted_loss_bound {A B V t x y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    t*x*y*A ≤ (t*(x+y)+x*y)*(3*t*loss3 A B V+x*B+y*V) := by
  let m := max (|Real.sqrt A-Real.sqrt B|-Real.sqrt V) 0
  let b := Real.sqrt B
  let v := Real.sqrt V
  have a : Real.sqrt A ≤ m+b+v := by
    have s : Real.sqrt A-b-v ≤ m :=
      (sub_le_sub (le_abs_self _) (le_refl v)).trans (le_max_left _ _)
    linarith only [s]
  have l : A ≤ (m+b+v)^2 := by
    simpa only [Real.sq_sqrt ha] using pow_le_pow_left₀ (Real.sqrt_nonneg A) a 2
  have hb' : b^2=B := Real.sq_sqrt hb
  have hv' : v^2=V := Real.sq_sqrt hv
  have e : loss3 A B V = m^2/3 := rfl
  calc
    _ ≤ t*x*y*(m+b+v)^2 := mul_le_mul_of_nonneg_left l (by positivity)
    _ ≤ t*x*y*(m+b+v)^2 +
          (y*(t*m-x*b)^2 + x*(t*m-y*v)^2 + t*(x*b-y*v)^2) :=
        le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [e,← hb',← hv']; ring

/-- Cast the integer dual data once, before using the semidefinite bound. -/
private theorem binary_bound (p : Dual) {B V U : ℝ} {W : M 4 4}
    (hg : fullGram W = gram3 (point B V U)) (hh : 0 < p.h)
    (hh' : 0 < 6*unitD^2-4*p.a^2-12*p.c^2) (hd : 0 < p.det) :
    4*(p.det:ℝ)*(score3 (point B V U)-1/2) ≤
      (p.qa:ℝ)*(3-B-V)+(p.qv:ℝ)*V+(p.qb:ℝ)*B+(p.qu:ℝ)*U+(p.qd:ℝ) := by
  have h : 0 < (p.h:ℝ) := by exact_mod_cast hh
  have h' : 0 < ((6*unitD^2-4*p.a^2-12*p.c^2:Int):ℝ) := by exact_mod_cast hh'
  have d : 0 < (p.det:ℝ) := by exact_mod_cast hd
  have d' := d
  simp only [Dual.det,Dual.h,Dual.k,Dual.l] at h d'
  push_cast at h h' d'
  obtain ⟨Q,hq,hn,H⟩ := dual_form p.a p.b p.c p.d unitD h h' d'
  have hn' : (Q - ((p.det:ℝ):ℂ) • signed).PosSemidef := by
    simp only [Dual.det,Dual.h,Dual.k,Dual.l]
    push_cast
    push_cast at hn
    exact hn
  have b := dual_mat hg d hq hn'
  rw [H] at b
  simp only [Dual.qa,Dual.qv,Dual.qb,Dual.qu,Dual.qd,Dual.diag,Dual.h,Dual.k,Dual.l]
  push_cast
  exact b

/-- Every dual certificate accepted by the checker supplies an affine
majorant for the score less one half. The denominator stays positive
and the coefficient of the link is strictly negative. -/
theorem majorant (p : Dual) (valid : p.valid = true) {B V U : ℝ} {W : M 4 4}
    (hg : fullGram W = gram3 (point B V U)) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (ha : 0 ≤ 3-B-V) :
    let o := p.line
    0 < o.den ∧ o.cu < 0 ∧ 0 < o.w ∧
      (o.den:ℝ) * (score3 (point B V U) - loss3 (3-B-V) B V / 5 - 1/2) ≤
        (o.ca:ℝ)*(3-B-V)+o.cb*B+o.cv*V+o.cu*U+o.cd := by
  simp only [Dual.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨hh,hh'⟩,hd⟩,hx⟩,hy⟩,hw⟩,hn⟩ := valid
  have ht : 0 < unitD := by norm_num [unitD]
  have hr : 0 < p.r := by unfold Dual.r; positivity
  refine ⟨show 0 < 60*p.det*p.r*unitD by positivity,hn,hw,?_⟩
  have b := binary_bound p hg hh hh' hd
  have t : 0 < (unitD:ℝ) := by exact_mod_cast ht
  have x : 0 < (p.x:ℝ) := by exact_mod_cast hx
  have y : 0 < (p.y:ℝ) := by exact_mod_cast hy
  have d : 0 < (p.det:ℝ) := by exact_mod_cast hd
  have r : 0 < (p.r:ℝ) := by exact_mod_cast hr
  have loss : (unitD:ℝ)*p.x*p.y*(3-B-V) ≤
      (p.r:ℝ)*(3*unitD*loss3 (3-B-V) B V+p.x*B+p.y*V) := by
    unfold Dual.r
    push_cast
    exact weighted_loss_bound ha hb hv t x y
  simp only [Dual.line]
  push_cast
  linear_combination (15*(p.r:ℝ)*unitD)*b + (4*(p.det:ℝ))*loss

end
end Birrell.Decode.Cross
