module

public import Birrell.CrossDualDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Mat" => M 4 4
set_option maxHeartbeats 10000000

/-- Entries of a quadratic form in two real columns. -/
private def bi (h k l x y u v : ℝ) : ℝ := k*x*u+l*(x*v+y*u)+h*y*v

private def form (h k l : ℝ) (x y : Fin 4 → ℝ) : Mat :=
  of fun i j => ↑(bi h k l (x i) (y i) (x j) (y j))

private theorem form_psd {h k l : ℝ} (hh : 0 < h) (hd : 0 < h*k-l^2)
    (x y : Fin 4 → ℝ) : (form h k l x y).PosSemidef := by
  let m := fun i => (x i:ℂ)
  let n := fun i => ((l*x i+h*y i:ℝ):ℂ)
  let Z := (((h*k-l^2:ℝ):ℂ) • vecMulVec m (star m)) + vecMulVec n (star n)
  have hp : Z.PosSemidef :=
    ((posSemidef_vecMulVec_self_star m).smul (Complex.zero_le_real.mpr hd.le)).add
      (posSemidef_vecMulVec_self_star n)
  have e : Z = (h:ℂ) • form h k l x y := by
    ext i j : 2
    simp [Z,m,n,form,bi,vecMulVec]
    ring
  have nz : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpos := hp.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hh.le))
  rw [e,Complex.ofReal_inv,inv_smul_smul₀ nz] at hpos
  exact hpos

private def p : Fin 4 → ℝ := ![1,1,1,0]
private def q : Fin 4 → ℝ := ![0,0,0,1]
private def r : Fin 4 → ℝ := ![1,-1,0,0]
private def s : Fin 4 → ℝ := ![1,1,-2,0]

private def metric (x y z w X Y Z W : ℝ) := x*X/3+y*Y-z*Z/2-w*W/6

private theorem signed_entry (i j : Fin 4) :
    signed i j = (metric (p i) (q i) (r i) (s i) (p j) (q j) (r j) (s j) : ℂ) := by
  fin_cases i <;> fin_cases j <;> norm_num [signed,metric,p,q,r,s]

private theorem bi_identity (a b c d t x y z w X Y Z W : ℝ) :
    let h := 3*t^2-2*a^2-6*b^2
    let k := t^2-2*c^2-6*d^2
    let l := 2*a*c+6*b*d
    let h' := 2*t^2-4*a^2/3-4*c^2
    let k' := 6*t^2-12*b^2-36*d^2
    let l' := 4*a*b+12*c*d
    bi h k l (t*x+a*z+b*w) (t*y+c*z+d*w)
      (t*X+a*Z+b*W) (t*Y+c*Z+d*W) -
      (h*k-l^2)*metric x y z w X Y Z W =
    1/4*bi h' k' l' (t*z+2*a/3*x+2*c*y) (t*w+2*b*x+6*d*y)
      (t*Z+2*a/3*X+2*c*Y) (t*W+2*b*X+6*d*Y) := by
  simp only [bi,metric]
  ring

private def first (a b t : ℝ) : Fin 4 → ℝ := fun i => t*p i + a*r i + b*s i
private def second (c d t : ℝ) : Fin 4 → ℝ := fun i => t*q i + c*r i + d*s i

private theorem form_trace (a b c d t h k l A V B U : ℝ) :
    let diagTerm := fun m n : ℝ => k*m^2+2*l*m*n+h*n^2
    (form h k l (first a b t) (second c d t) * Cost.block A V B 1 U).trace.re =
      diagTerm (t+a+b) (c+d)*A + diagTerm (t-a+b) (-c+d)*V +
      diagTerm (t-2*b) (-2*d)*B + 2*(l*(t-2*b)*t-2*h*d*t)*U+h*t^2 := by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,form,Cost.block,bi,first,second,
    p,q,r,s,Complex.mul_re]
  ring

/-- A positive majorant of the signed Fourier form. Its excess is positive
by a second completed square on the complementary two-dimensional space. -/
theorem dual_form (a b c d t : ℝ) :
    let h := 3*t^2-2*a^2-6*b^2
    let k := t^2-2*c^2-6*d^2
    let l := 2*a*c+6*b*d
    let δ : ℝ := h*k-l^2
    let diagTerm := fun m n : ℝ => k*m^2+2*l*m*n+h*n^2
    0 < h → 0 < 6*t^2-4*a^2-12*c^2 → 0 < δ →
    ∃ Q : M 4 4, Q.PosSemidef ∧ (Q - (δ:ℂ) • signed).PosSemidef ∧
      ∀ A V B U : ℝ, (Q * Cost.block A V B 1 U).trace.re =
        diagTerm (t+a+b) (c+d)*A + diagTerm (t-a+b) (-c+d)*V +
        diagTerm (t-2*b) (-2*d)*B + 2*(l*(t-2*b)*t-2*h*d*t)*U+h*t^2 := by
  intro h k l δ diagTerm hh hh' hd
  let h' := 2*t^2-4*a^2/3-4*c^2
  let k' := 6*t^2-12*b^2-36*d^2
  let l' := 4*a*b+12*c*d
  let m := first a b t
  let n := second c d t
  let m' := fun i => t*r i+2*a/3*p i+2*c*q i
  let n' := fun i => t*s i+2*b*p i+6*d*q i
  have hp : 0 < h' := by unfold h'; linarith
  have dp : 0 < h'*k'-l'^2 := by
    rw [show h'*k'-l'^2=4*δ by unfold h' k' l' δ h k l; ring]
    exact mul_pos (by norm_num) hd
  refine ⟨form h k l m n, form_psd hh hd m n, ?_, form_trace a b c d t h k l⟩
  have e : form h k l m n - (δ:ℂ) • signed = (1/4:ℂ) • form h' k' l' m' n' := by
    ext i j : 2
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,signed_entry,Matrix.smul_apply,smul_eq_mul]
    have he := congrArg Complex.ofReal
      (bi_identity a b c d t (p i) (q i) (r i) (s i) (p j) (q j) (r j) (s j))
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul (1/4:ℝ),
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at he
    exact he
  rw [e]
  exact (form_psd hp dp m' n').smul (by norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ 1/4)

end
end Birrell.Decode.Cross

