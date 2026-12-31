module

public import Birrell.BrChoice

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4

/-- For a traceless spectrum, the positive and negative parts each carry half
of its total absolute mass. This also covers any multiplicities of zero. -/
private theorem traceless_mass (d : Fin 4 → ℝ) (ht : ∑ i, d i = 0) :
    2 * ∑ i, d i * d i ≤ (∑ i, |d i|)^2 := by
  have aux (i : Fin 4) : 2 * |d i| ≤ ∑ j, |d j| := by
    have h₁ := Finset.single_le_sum (f := fun j => |d j| - d j)
      (fun j _ => sub_nonneg.mpr (le_abs_self _)) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (f := fun j => |d j| + d j)
      (fun j _ => neg_le_iff_add_nonneg.mp (neg_le_abs _)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,ht] at h₁
    rw [Finset.sum_add_distrib,ht] at h₂
    rcases le_total 0 (d i) with g|g
    · rw [abs_of_nonneg g] at h₂ ⊢
      linarith only [h₂]
    · rw [abs_of_nonpos g] at h₁ ⊢
      linarith only [h₁]
  rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    2 * (d i * d i) = |d i| * (2 * |d i|) := by nlinarith only [sq_abs (d i)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (aux i) (abs_nonneg _)

private theorem second_moment {A W : Mat} (h : BalancedSign A W) {c : ℝ}
    (ht : A.trace = 0) (hc : 16 * (A*A).trace = 2*(c:ℂ)) :
    0 ≤ 2*traceNorm A ∧ c ≤ (2*traceNorm A)^2 := by
  obtain ⟨V,d,s,he,_⟩ := h.basis
  rw [he,spectral_trace,Complex.ofReal_eq_zero] at ht
  rw [he,spectral_mul,spectral_trace] at hc
  rw [he,spectral_traceNorm]
  have h₂ : 16 * (∑ i,d i*d i) = 2*c := by exact_mod_cast hc
  exact ⟨by positivity, by linarith only [traceless_mass d ht,h₂]⟩

/-- The right branch of the cyclic cubic is the one selected by the trace norm
of the optimal binary readout, even for singular Gram matrices. -/
theorem cyclic_branch {W : Mat} {p : Triple} (he : fullGram W = gram3 p) :
    0 ≤ biasP p ∧ biasC p ≤ biasP p ^ 2 := by
  let X := (4:ℂ) • (W * pairDiag)
  let Y := Wᴴ
  let Z := walsh (colOuter W W) 0
  have xy : X*Y = (4:ℂ) • Z := by
    rw [show X = (4:ℂ) • (W * pairDiag) from rfl, Matrix.smul_mul]
    congr 1
    ext i j : 2
    simp [Y,Z,walsh,colOuter,pairDiag,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  have yx : Y*X = cyclicSigned p := by
    rw [cyclicSigned,← show fullGram W = chart (replicate3 p) from he,fullGram]
    simp only [Y,X,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  obtain ⟨O,h⟩ := column_sign W 0
  rw [cyclic_raw he]
  refine second_moment h ?_ ?_
  · have ht := cyclicSigned_one p
    rw [← yx,trace_mul_comm,xy,trace_smul,smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  · have t : (X*Y*(X*Y)).trace = (Y*X*(Y*X)).trace := by
      rw [← Matrix.mul_assoc,trace_mul_comm _ Y]
      simp only [Matrix.mul_assoc]
    rw [xy,yx,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,cyclicSigned_two] at t
    norm_num at t
    exact t

theorem cyclic_root {W : Mat} {p : Triple} (he : fullGram W = gram3 p)
    (hp : 0 < biasP p) :
    biasP p ^ 2 = biasC p + Real.sqrt (4 * biasA p + biasK p ^ 2 / biasP p ^ 2) := by
  have h : biasK p ^ 2 / biasP p ^ 2 = (biasP p ^ 2 - biasC p)^2 - 4*biasA p :=
    (div_eq_iff (pow_ne_zero 2 hp.ne')).mpr ((cyclic_polynomial he).symm.trans (mul_comm _ _))
  rw [h,add_sub_cancel,Real.sqrt_sq (sub_nonneg.mpr (cyclic_branch he).2)]
  ring

end
end Birrell.Decode.Cross
