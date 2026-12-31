module

public import Birrell.CrossDualDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4

open Cost
set_option maxHeartbeats 2200000
variable {B V U : ℝ} {W : Mat}

private theorem cyclic_last {p : Triple} (hg : fullGram W = gram3 p) :
    4*(score3 p-1/2) = 2*bias W 2 := by
  have he : fullGram W = chart (replicate3 p) := hg
  change biasP p = _
  rw [cyclic_raw he]
  let T := relabel rotateLabels (fun _ => 1) W
  have e : fullGram T = fullGram W := by
    unfold T
    rw [relabel_gram,he]
    simp only [gauge,diagonal_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    exact (chart_spin (replicate3 p)).symm
  have b : bias W=bias T := equal_gram_bias (by
    unfold fullGram at e
    exact (smul_right_injective _ (by norm_num : (4:ℂ) ≠ 0)) e.symm)
  have h := relabel_outer rotateLabels (u:=fun _ => 1) (by simp) W
  congr 1
  apply (congrFun b 0).trans
  unfold bias T
  rw [h]
  have l : walsh (fun i => colOuter W W (rotateLabels i)) 0 = -walsh (colOuter W W) 2 := by
    simp [walsh,rotateLabels,cycle]; abel
  rw [l,traceNorm,traceNorm,CFC.abs_neg]

private def lastSign : Mat := Matrix.diagonal ![1,-1,-1,1]

private theorem sign_change : base*signed = lastSign*base := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [base,signed,lastSign,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

private theorem signed_walsh (W : Mat) :
    W*base*signed*(W*base)ᴴ = walsh (colOuter W W) 2 := by
  have z : base * baseᴴ = 1 := base_unitary.2
  rw [Matrix.mul_assoc W base signed,sign_change,conjTranspose_mul,
    ← Matrix.mul_assoc W lastSign,Matrix.mul_assoc (W*lastSign),← Matrix.mul_assoc base,
    z,Matrix.one_mul]
  ext i j : 2
  simp [walsh,colOuter,lastSign,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

private theorem walsh_zero {p : Triple} (hg : fullGram W = gram3 p) :
    (walsh (colOuter W W) 2).trace = 0 := by
  have z : base * baseᴴ = 1 := base_unitary.2
  rw [← signed_walsh,Matrix.mul_assoc W base signed,sign_change,conjTranspose_mul,
    ← Matrix.mul_assoc W lastSign,Matrix.mul_assoc (W*lastSign),← Matrix.mul_assoc base,
    z,Matrix.one_mul,trace_mul_comm,← Matrix.mul_assoc]
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [mul_zero,← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← fullGram,hg]
  simp only [Matrix.trace,diag_apply,lastSign,Matrix.mul_diagonal,show gram3 p = chart (replicate3 p) from rfl,chart_diag]
  norm_num [Fin.sum_univ_four]

private theorem gram_change (hg : fullGram W = gram3 (point B V U)) :
    fullGram (W*base) = block (3-B-V) V B 1 U := by
  let p := point B V U
  obtain ⟨a,b,v,u⟩ := modes B V U
  have g : gram3 (point B V U) = cyclicMat 1 p.1 p.2.1 p.2.2 1 := by
    simp [gram3,chart,replicate3,cyclicMat,p]
  have z : baseᴴ*base = 1 := base_unitary.1
  rw [fullGram,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc baseᴴ Wᴴ,
    ← Matrix.smul_mul,← Matrix.mul_smul,← fullGram,hg,g,Matrix.mul_assoc,transform,
    ← Matrix.mul_assoc,z,Matrix.one_mul,show 1-p.1+d*p.2.1 = 3-B-V from a,
    show 1-p.1-d*p.2.1 = V from v,show 1+2*p.1=B from b,show d*p.2.2=U from u]

private theorem tr_pair {A B : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [hd,star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same D).trace_nonneg).1

private theorem dual_trace {A T : Mat} {δ : ℝ} (ha : A.IsHermitian) (hz : A.trace = 0)
    (ht : T.PosSemidef) (hn : (T-(δ:ℂ) • A).PosSemidef) :
    δ * traceNorm A ≤ 2*T.trace.re := by
  obtain ⟨E,F,h,hb⟩ := attaining_pair ha
  have w := tr_pair h.1 hn
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at w
  have z : (E*A).trace.re + (F*A).trace.re = 0 := by
    rw [← Complex.add_re,← trace_add,← Matrix.add_mul,h.2.2,Matrix.one_mul,hz,Complex.zero_re]
  have t : (E*T).trace.re + (F*T).trace.re = T.trace.re := by
    rw [← Complex.add_re,← trace_add,← Matrix.add_mul,h.2.2,Matrix.one_mul]
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at hb
  linarith only [w,tr_pair h.2.1 ht,t,congrArg (δ * ·) hb,congrArg (δ * ·) z]

private theorem tr_block (Y Q : Mat) :
    (Q * fullGram Y).trace.re = 4 * (Y*Q*Yᴴ).trace.re := by
  rw [fullGram, Matrix.mul_smul,trace_smul,← Matrix.mul_assoc, trace_mul_comm (Q*Yᴴ),
    ← Matrix.mul_assoc,smul_eq_mul]
  simp [Complex.mul_re]

/-- Semidefinite dual upper bound on the cyclic score in the Fourier
basis. Both dual feasibility checks are independent of the preparations. -/
theorem dual_mat {Q : Mat} {δ : ℝ} (hg : fullGram W = gram3 (point B V U))
    (hd : 0 < δ) (hq : Q.PosSemidef) (hn : (Q - (δ:ℂ) • signed).PosSemidef) :
    4*δ*(score3 (point B V U)-1/2) ≤ (Q * block (3-B-V) V B 1 U).trace.re := by
  have _ := hd
  have h := hn.mul_mul_conjTranspose_same (W*base)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,signed_walsh] at h
  have t := dual_trace (column_herm W 2) (walsh_zero hg)
    (hq.mul_mul_conjTranspose_same (W*base)) h
  change δ * bias W 2 ≤ _ at t
  rw [← gram_change hg,tr_block]
  linarith only [congrArg (δ * ·) (cyclic_last hg),t]

end
end Birrell.Decode.Cross
