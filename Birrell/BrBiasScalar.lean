module

public import Birrell.CurvBranch

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4
set_option maxHeartbeats 3500000


private theorem sign_pair_square (d s : Fin 4 → ℝ) (ht : ∑ i,d i = (0:ℝ))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ts : ∑ i,s i = (0:ℝ)) (hr : ∀ i,s i*d i= |d i|) :
    (∑ i, |d i|)^2 = (2*(d 0 + d 1))^2 ∨
    (∑ i, |d i|)^2 = (2*(d 0 + d 2))^2 ∨
    (∑ i, |d i|)^2 = (2*(d 0 + d 3))^2 := by
  simp only [← hr,Fin.sum_univ_four] at ht ts ⊢
  rcases hs 0 with e0|e0 <;> rcases hs 1 with e1|e1 <;> rcases hs 2 with e2|e2 <;>
    rcases hs 3 with e3|e3 <;> norm_num [e0,e1,e2,e3] at ts
  all_goals simp only [e0,e1,e2,e3]
  all_goals
    first | left; apply sq_eq_sq_iff_eq_or_eq_neg.mpr; solve | left;linarith | right;linarith
          | right;left; apply sq_eq_sq_iff_eq_or_eq_neg.mpr; solve | left;linarith | right;linarith
          | right;right; apply sq_eq_sq_iff_eq_or_eq_neg.mpr; solve | left;linarith | right;linarith

private theorem pair_polynomial (d : Fin 4 → ℝ) {a c k : ℝ} (ht : ∑ i,d i = (0:ℝ))
    (hc : 16 * (∑ i,d i*d i) = 2*c)
    (hk : 64 * (∑ i,d i*d i*d i) = 3*k)
    (ha : 256 * (∏ i,d i) = a)
    (h : (∑ i, |d i|)^2 = (2*(d 0 + d 1))^2 ∨
      (∑ i, |d i|)^2 = (2*(d 0 + d 2))^2 ∨
      (∑ i, |d i|)^2 = (2*(d 0 + d 3))^2) :
    (2 * ∑ i, |d i|)^2 * (((2 * ∑ i, |d i|)^2-c)^2 - 4*a) = k^2 := by
  have c' : c = 8 * ∑ i,d i*d i := by linarith
  have k' : k = 64/3 * ∑ i,d i*d i*d i := by linarith
  simp [Fin.sum_univ_succ,Fin.prod_univ_succ] at ht ha c' k'
  have w : d 3 = -(d 0 + d 1 + d 2) := by linarith
  rw [mul_pow,c',k',← ha]
  rcases h with h|h|h <;> rw [h,w] <;> ring

private theorem diagonal_det (V : unitary Mat) (d : Fin 4 → ℝ) :
    (spectralMat V d).det = ↑(∏ i, d i) := by
  have h := congrArg Matrix.det (show (V : Mat) * (V : Mat)ᴴ = 1 from V.property.2)
  rw [det_mul,det_one] at h
  rw [spectralMat,det_mul,det_mul,det_diagonal,mul_right_comm,h,one_mul,Complex.ofReal_prod]

theorem bias_polynomial {A W : Mat} (h : BalancedSign A W) {a c k : ℝ}
    (ht : A.trace = 0)
    (hc : 16 * (A*A).trace = 2*(c:ℂ))
    (hk : 64 * (A*A*A).trace = 3*(k:ℂ))
    (ha : 256 * A.det = (a:ℂ)) :
    (2*traceNorm A)^2 * (((2*traceNorm A)^2-c)^2 - 4*a) = k^2 := by
  have ts := h.traceless
  obtain ⟨V,d,s,he,hv,hs,hr,_⟩ := h.basis
  rw [hv,spectral_trace,Complex.ofReal_eq_zero] at ts
  rw [he,spectral_trace,Complex.ofReal_eq_zero] at ht
  rw [he,spectral_mul,spectral_trace] at hc
  rw [he,spectral_mul,spectral_mul,spectral_trace] at hk
  rw [he,diagonal_det] at ha
  rw [he,spectral_traceNorm]
  exact pair_polynomial d ht (by exact_mod_cast hc) (by exact_mod_cast hk)
    (by exact_mod_cast ha) (sign_pair_square d s ht hs ts hr)

end
end Birrell.Decode
