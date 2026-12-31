module

public import Birrell.CrossSpecDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Mat" => M 4 4
set_option maxHeartbeats 2500000

private theorem pair_bound (s w : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hm : 2 ≤ ∑ i, w i) :
    ∃ i j, i ≠ j ∧ s i + s j ≤ ∑ k, w k * s k := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  have ne : (Finset.univ.erase i).Nonempty :=
    Finset.card_pos.mp (by simp [Finset.card_erase_of_mem])
  obtain ⟨j,hj,hk⟩ := Finset.exists_min_image _ s ne
  refine ⟨i,j,(Finset.mem_erase.mp hj).1.symm,?_⟩
  have each (k : Fin 4) : w k * s j + (if k=i then s i-s j else 0) ≤ w k * s k := by
    by_cases e : k = i
    · rw [e,ite_eq_left rfl]
      linarith only [mul_nonneg (sub_nonneg.mpr (hw i).2)
        (sub_nonneg.mpr (hi j (Finset.mem_univ _)))]
    · rw [ite_eq_right e,add_zero]
      exact mul_le_mul_of_nonneg_left (hk k (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)) (hw k).1
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun k _ => each k)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] at tot
  linarith only [tot,mul_le_mul_of_nonneg_right hm (hs j)]

private theorem rank_projection {Y : Mat} (hy : Y.IsHermitian) (hr : Y.rank ≤ 2) :
    ∃ P : Mat, IsStarProjection P ∧ P.rank ≤ 2 ∧ P * Y = Y := by
  let s := Finset.univ.filter fun i => hy.eigenvalues i ≠ 0
  have small : s.card ≤ 2 := by
    unfold s
    rw [← Fintype.card_subtype, ← hy.rank_eq_card_non_zero_eigs]
    exact hr
  let f : Fin 4 → ℝ := fun i => if i ∈ s then 1 else 0
  let Q := hy.eigenvectorUnitary
  let P := spectralMat Q f
  have idem : P * P = P := by
    unfold P
    rw [spectral_mul]
    apply congrArg (spectralMat Q)
    funext i
    by_cases e : i ∈ s <;> simp [f,e]
  have hp : IsStarProjection P := ⟨idem,spectral_herm Q f⟩
  have tr : (P.rank : ℝ) = s.card := by
    rw [← projection_rank_trace hp]
    unfold P
    rw [spectral_trace,Complex.ofReal_re]
    simp [f]
  refine ⟨P,hp,(show P.rank = s.card by exact_mod_cast tr).le.trans small,?_⟩
  conv_lhs => rhs; rw [spectral_rep hy]
  conv_rhs => rw [spectral_rep hy]
  change spectralMat Q f * spectralMat Q hy.eigenvalues = _
  rw [spectral_mul]
  apply congrArg (spectralMat Q)
  funext i
  by_cases e : hy.eigenvalues i = 0 <;> simp [f,s,e]

private theorem hermitian_proj_psd {P : Mat} (h : IsStarProjection P) : P.PosSemidef := by
  have g := posSemidef_conjTranspose_mul_self P
  rwa [show Pᴴ = P from h.isSelfAdjoint,show P*P = P from h.isIdempotentElem] at g

/-- A rank-two positive compression leaves at least the sum of two
distinct spectral slots in the residual trace. Repeated levels are allowed. -/
theorem pair_residual {Y : Mat} {Q : unitary Mat} {s : Fin 4 → ℝ}
    (hy : Y.PosSemidef) (hr : Y.rank ≤ 2) (hle : Y ≤ spectralMat Q s) :
    (∀ i, 0 ≤ s i) ∧ ∃ i j, i ≠ j ∧
      s i+s j ≤ (spectralMat Q s - Y).trace.re := by
  have e : (Q:Mat)ᴴ * Q = 1 := Q.property.1
  have f : (Q:Mat) * (Q:Mat)ᴴ = 1 := Q.property.2
  have lo (i) : 0 ≤ s i := by
    have h := ((hy.nonneg.trans hle).posSemidef).conjTranspose_mul_mul_same (Q:Mat)
    rw [spectralMat,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_assoc,
      e,Matrix.mul_one] at h
    exact_mod_cast Matrix.posSemidef_diagonal_iff.mp h i
  obtain ⟨P,hp,pr,py⟩ := rank_projection hy.isHermitian hr
  let w (i : Fin 4) := (((Q:Mat)ᴴ * (1-P) * Q) i i).re
  have slots (i) : w i ∈ Set.Icc (0:ℝ) 1 := by
    have low := (hermitian_proj_psd hp.one_sub).conjTranspose_mul_mul_same (Q:Mat)
    have high := (hermitian_proj_psd hp).conjTranspose_mul_mul_same (Q:Mat)
    refine ⟨(Complex.nonneg_iff.mp low.diag_nonneg).1,?_⟩
    unfold w
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,e,Matrix.sub_apply,Matrix.one_apply_eq,
      Complex.sub_re,Complex.one_re]
    exact sub_le_self _ (Complex.nonneg_iff.mp high.diag_nonneg).1
  have mass : 2 ≤ ∑ i, w i := by
    have r : (P.rank:ℝ) ≤ 2 := by exact_mod_cast pr
    have tr : ((Q:Mat)ᴴ * (1-P) * Q).trace = (1-P).trace := by
      rw [trace_mul_comm,← Matrix.mul_assoc,f,Matrix.one_mul]
    rw [show (∑ i, w i) = ((Q:Mat)ᴴ * (1-P) * Q).trace.re by
      simp [w,Matrix.trace,Complex.re_sum],tr,trace_sub,Complex.sub_re,projection_rank_trace hp]
    norm_num
    linarith
  obtain ⟨i,j,ij,hij⟩ := pair_bound s w lo slots mass
  refine ⟨lo,i,j,ij,hij.trans ?_⟩
  have nn := (sub_nonneg.mpr hle).posSemidef.mul_mul_conjTranspose_same P
  have nz := (Complex.nonneg_iff.mp nn.trace_nonneg).1
  rw [show Pᴴ=P from hp.isSelfAdjoint,trace_mul_comm,← Matrix.mul_assoc,
    show P*P=P from hp.isIdempotentElem,Matrix.mul_sub,py,trace_sub,Complex.sub_re] at nz
  have sw : ((1-P) * spectralMat Q s).trace.re = ∑ i, w i*s i := spectral_pairing Q s _
  rw [← sw,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,trace_sub,Complex.sub_re]
  linarith

end
end Birrell.Decode.Cross

