module

public import Birrell.BrPlane

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem cyclic_plane {τ : ℝ} (hl : -1/3 < τ) (hr : τ < 1) {A : Mat}
    (ha : WeightedFour A) (hc : cyclic (fullGram A)) (htube : tube (weightedH τ (fullGram A))) :
    ∃ X : Mat, WeightedFour X ∧ fullGram X = fullGram A ∧
      charge J (letters4 X) τ 3 = tailCost (weightedH τ (fullGram A)) ∧
      ∀ i, (J * letters4 X (cycle i)).trace = (J * letters4 X i).trace := by
  let w := wt τ 3
  let U := scaled w
  let B := A*U
  have nn (i) := (wt_pos hl hr 3 i).le
  have tr : (B*Bᴴ).trace=1 := by
    rw [trace_mul_comm]
    unfold B U
    rw [conjTranspose_mul,scaled_herm,← Matrix.mul_assoc,Matrix.mul_assoc (scaled w) Aᴴ A]
    simp only [Matrix.trace,diag_apply,scaled,mul_diagonal,
      diagonal_mul,diag_weighted.mp ha]
    have s (i) : (↑(Real.sqrt (w i)) : ℂ)*(1/4)*↑(Real.sqrt (w i))=↑(w i)/4 := by
      rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (nn i)]
      ring
    simp only [s,← Finset.sum_div,← Complex.ofReal_sum,w,wt_sum];norm_num
  obtain ⟨q,a,b,V,ho,he⟩ := ordered_scaled tr
  let Y := frame V (spec q a b)

  have eq : priorGram (weightedH τ (fullGram A)) = Bᴴ * B := by
    simp only [priorGram,weightedH,fullGram,B,U,w,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      conjTranspose_mul,scaled_herm,Matrix.mul_assoc]
    norm_num

  let L : Mat := Matrix.diagonal fun i => (↑(Real.sqrt (w i)):ℂ)⁻¹
  have ul : U*L=1 ∧ L*U=1 := by
    have n (i) : (↑(Real.sqrt (w i)):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (wt_pos hl hr 3 i)).ne'
    simp [U,scaled,L,diagonal_mul_diagonal,n]
  let X := Y*L
  have y : X*U=Y := by unfold X;rw [Matrix.mul_assoc,ul.2,Matrix.mul_one]
  have fg : Yᴴ*Y=Bᴴ*B := (frame_gram V ho.nn).trans he.symm
  have gram : Xᴴ*X=Aᴴ*A := by
    rw [show X = Y*L from rfl,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ,fg]
    have q : B*L=A := by unfold B;rw [Matrix.mul_assoc,ul.1,Matrix.mul_one]
    rw [Matrix.mul_assoc Bᴴ,q,← Matrix.mul_assoc,← conjTranspose_mul,q]
  refine ⟨X,diag_weighted.mpr (gram.symm ▸ diag_weighted.mp ha),by rw [fullGram,gram];rfl,?_,?_⟩
  · rw [tail_spec htube ho (eq.trans he)]
    change charge J (fun i => (4:ℂ) • pureLetters X i) τ 3 = q
    rw [scaled_cost hl hr,y,J_cost V ho]
  have h := four_spec (eq.trans he)
  have t := htube
  rw [h] at t
  have sep := separated t (fun _ _ l => mul_le_mul_of_nonneg_left (ho.desc l) (by norm_num))
    (by rw [← Finset.mul_sum,spec_sum];norm_num)
  have inv : IsUnit (Yᴴ*Y) := by
    rw [frame_gram V ho.nn]
    have k : (spectralMat V (spec q a b)).PosDef := by
      have m := tube_pos (spectral_herm _ _) t
      rw [← h] at m
      rw [← he,← eq]
      exact prior_pos m
    exact k.isUnit
  have ww : cyclic (Yᴴ*Y) := by
    rw [fg,← eq]
    have z : rot (fullGram A)=fullGram A := Matrix.ext hc
    have v := weighted_rotate τ (fullGram A)
    rw [z] at v
    intro i j
    have b := congrArg (fun D : Mat => D i j) v
    have e : cycle i = cycle j ↔ i=j := rotateLabels.injective.eq_iff
    simp only [rot,submatrix_apply,Matrix.sub_apply,Matrix.one_apply,e,sub_left_inj] at b
    simp only [priorGram,Matrix.smul_apply,b]
  have c := plane_cycle ww inv ho.desc (by linarith [sep.2.1,sep.2.2]) (frame_mean V ho.nn)
  have k (i) : (J * letters4 X i).trace = 4*(Xᴴ*J*X) i i := by
    simp only [letters4,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    congr 1
    simp only [J,Matrix.trace,diag_apply,diagonal_mul,colOuter,Matrix.of_apply]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro i
  have wcy : w (cycle i)=w i := by fin_cases i <;> simp [cycle,w,wt]
  rw [k,k]
  have l : Xᴴ*J*X=Lᴴ*(Yᴴ*J*Y)*L := by simp only [X,conjTranspose_mul,Matrix.mul_assoc]
  rw [l]
  have lh : Lᴴ=L := by simp [L]
  rw [lh]
  simp only [L,mul_diagonal,diagonal_mul,wcy,c i i]

end
end Birrell.Decode
