module

public import Birrell.LatProject

/-! Trace norms of differences for pure letters and for orthogonal mixed supports. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {A B : M d d}

/-- The formula also covers coinciding rays, where the difference vanishes. -/
private theorem norm_of_cubic {X : M d d} {r : ℝ} (hh : X.IsHermitian)
    (hc : X*X*X = (r:ℂ) • X) (ht : (X*X).trace = 2*(r:ℂ)) :
    traceNorm X = 2 * Real.sqrt r := by
  have hx : (X*X).PosSemidef := by
    simpa only [hh.eq] using posSemidef_conjTranspose_mul_self X
  have hr : 0 ≤ r := by
    have h := (Complex.nonneg_iff.mp hx.trace_nonneg).1
    rw [ht] at h
    norm_num at h
    linarith
  rcases hr.eq_or_lt with hz|hp
  · subst r
    have eq : X = 0 := by
      apply trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [hh.eq,ht]; norm_num
    simp [eq,traceNorm]
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have sq : s^2 = r := Real.sq_sqrt hp.le
  have a : CFC.abs X = ((s⁻¹:ℝ):ℂ) • (X*X) := by
    have ps := (hx.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hs.le))).nonneg
    rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) ps]
    change _ = Xᴴ * X
    rw [hh.eq,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,hc,
      Matrix.smul_mul,smul_smul,smul_smul]
    have e : s⁻¹ * s⁻¹ * r = 1 := by rw [← sq]; field_simp
    simp only [← Complex.ofReal_mul,e,Complex.ofReal_one,one_smul]
  rw [traceNorm,a,trace_smul,smul_eq_mul,ht]
  change _ = 2*s
  rw [← sq]
  norm_num [Complex.mul_re,Complex.mul_im]
  field_simp
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

/-- For pure letters the overlap squared is the trace of the product.
The two-state reduction is valid in any finite dimension. -/
theorem pure_norm (ha : Lat.Ray A) (hb : Lat.Ray B) :
    traceNorm (A-B) = 2 * Real.sqrt (1-(A*B).trace.re) := by
  have ta : (A*B).trace = ((A*B).trace.re : ℂ) := by
    have p := ha.1.1.isHermitian
    have h := (hb.1.1.mul_mul_conjTranspose_same A).trace_nonneg
    rw [p.eq,trace_mul_comm (A*B) A,← Matrix.mul_assoc,ha.sq] at h
    exact Complex.ext rfl (Complex.nonneg_iff.mp h).2.symm
  have tb : (B*A).trace = (A*B).trace := trace_mul_comm _ _
  apply norm_of_cubic (ha.1.1.isHermitian.sub hb.1.1.isHermitian)
  · have abb : A * B * B = A * B := by rw [Matrix.mul_assoc,hb.sq]
    have baa : B * A * A = B * A := by rw [Matrix.mul_assoc,ha.sq]
    simp only [Matrix.mul_sub,Matrix.sub_mul,ha.sq,hb.sq,ha.2 B,hb.2 A,abb,baa,tb,
      Complex.ofReal_sub,Complex.ofReal_one,← ta,sub_smul,one_smul,smul_sub]
    abel
  · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ha.sq,hb.sq,
      trace_sub,trace_sub,trace_sub,ha.1.2,hb.1.2,tb,Complex.ofReal_sub,Complex.ofReal_one,← ta]
    ring

/-- For perfectly distinguishable letters the difference has trace norm two,
including when the densities have higher rank. -/
theorem orthogonal_norm (ha : Density A) (hb : Density B) (h : A*B=0) :
    traceNorm (A-B) = 2 := by
  have k : B*A = 0 := by
    simpa [ha.1.isHermitian.eq,hb.1.isHermitian.eq] using congrArg Matrix.conjTranspose h
  have a : CFC.abs (A-B) = A+B := by
    rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) (ha.1.add hb.1).nonneg]
    change _ = (A-B)ᴴ * (A-B)
    simp [ha.1.isHermitian.eq,hb.1.isHermitian.eq,
      Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,h,k]
  rw [traceNorm,a,trace_add,ha.2,hb.2]
  norm_num

end
end Birrell.Decode.Few
