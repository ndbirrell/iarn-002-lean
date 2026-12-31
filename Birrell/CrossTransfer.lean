module

public import Birrell.CrossLarge
public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {W : M d 4} {P : M d d} {O : Fin 3 → M d d}
    {D : Fin 4 → M d d} {B V U : ℝ}

/-- Undo the uniform prior in the weighted columns. -/
def physical (W : M d 4) (i : Fin 4) : M d d := (4:ℂ) • pureLetters W i

/-- Compress the physical qubit projection to the labels. Its diagonal
retains each accepted probability, even in a larger ambient space. -/
theorem project_gram (hp : IsStarProjection P) (hr : P.rank = 2)
    (hg : (4:ℂ) • (Wᴴ*W) = gram3 (point B V U)) :
    ∃ X : M 4 4, X.PosSemidef ∧ X.rank ≤ 2 ∧ X ≤ gram3 (point B V U) ∧
      ∀ i, (X i i).re = (P*physical W i).trace.re := by
  let Y := (2:ℂ) • W
  have ps := posSemidef_conjTranspose_mul_self P
  rw [show Pᴴ=P from hp.isSelfAdjoint,show P*P=P from hp.isIdempotentElem] at ps
  have hrk : (Yᴴ*P*Y).rank ≤ 2 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr.le)
  refine ⟨Yᴴ*P*Y,ps.conjTranspose_mul_mul_same _,hrk,?_,?_⟩
  · have q := posSemidef_conjTranspose_mul_self (1-P)
    rw [conjTranspose_sub,conjTranspose_one,show Pᴴ=P from hp.isSelfAdjoint,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      show P*P=P from hp.isIdempotentElem,sub_self,sub_zero] at q
    have r := (q.conjTranspose_mul_mul_same Y).nonneg
    have eq : Yᴴ*Y=gram3 (point B V U) := by
      rw [← hg]
      simp only [Y,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      norm_num
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,eq,sub_nonneg] at r
  · intro i
    have eq : Yᴴ*P*Y=(4:ℂ) • (Wᴴ*P*W) := by
      simp only [Y,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      norm_num
    congr 1
    rw [eq,Matrix.smul_apply,physical,Matrix.mul_smul,trace_smul]
    congr 1
    simp only [Matrix.mul_apply,Matrix.trace,diag_apply,pureLetters,Matrix.of_apply,
      Matrix.conjTranspose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem physical_cost (W : M d 4) (P : M d d) :
    paperCost P (physical W) = projectorCost P (W*Wᴴ) := by
  have prior : withPrior (physical W) = pureLetters W := by
    funext i
    rw [withPrior,physical,smul_smul]
    norm_num
  rw [paper_cost_eq,show meanState (physical W) = ∑ i, withPrior (physical W) i by
    rw [meanState,Finset.smul_sum];rfl,prior,pure_mean]

/-- Global tangent at zero for the readouts and plane of the supplied tuple. -/
theorem physical_line (hw : WeightedFour W) (hp : IsStarProjection P) (hr : P.rank = 2)
    (ho : ∀ j, BinaryObservable (O j)) :
    pureScore W O ≤ R 0 + 2/Real.sqrt 3 * paperCost P (physical W) := by
  have hh : 0 ≤ slack 0 (projectorCost P (W*Wᴴ)) (pureScore W O) := by
    rw [pureScore,as_margin (by norm_num) (by norm_num)]
    exact (pure_margin le_rfl (by norm_num) hp hr.le ho _ hw).1
  rw [slack,sub_zero,mul_zero,sub_zero] at hh
  have cp := C_pos (e:=0) le_rfl (by norm_num)
  have eq : C 0 * Real.sqrt 3 = 1 := by
    simp only [C,S,mul_zero,zero_mul,add_zero]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3)]
    norm_num
  have b : 2/Real.sqrt 3 = 8/(12*C 0) := by
    have s : Real.sqrt 3 = 3*C 0 := by
      have k : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination -(Real.sqrt 3)*eq + C 0*k
    rw [div_eq_div_iff (by positivity) (by positivity),s]
    ring
  rw [physical_cost,b]
  field_simp
  linarith

/-- The Gram representation and all readout estimates are valid in the
original ambient dimension, with any binary observables and any exclusion
measurement omitting label three. -/
theorem transfer (hw : WeightedFour W) (hp : IsStarProjection P) (hr : P.rank = 2)
    (ho : ∀ j, BinaryObservable (O j)) (hd : NullExclusion D) (hm : D 3=0)
    (hg : (4:ℂ) • (Wᴴ*W) = gram3 (point B V U)) :
    (∃ X : M 4 4, fullGram X = gram3 (point B V U)) ∧
    pureScore W O ≤ score3 (point B V U) ∧ loss3 (3-B-V) B V ≤ matchLoss (physical W) D ∧
    pureScore W O ≤ R 0 + 2/Real.sqrt 3 * paperCost P (physical W) := by
  obtain ⟨q,a,b,F,hs,he⟩ := gram_spectrum hw
  obtain ⟨T,ht,f,g⟩ := transport hs.nn he
  let X := frame F (spec q a b)
  have eg : fullGram X = gram3 (point B V U) := by
    rw [fullGram,show Xᴴ*X = _ from frame_gram F hs.nn,← he,hg]
  refine ⟨⟨X,eg⟩,?_,?_,physical_line hw hp hr ho⟩
  · have r (j) : response (pureLetters W) O j ≤ bias X j := by
      rw [← f]
      exact (le_abs_self _).trans (cmp_bound (ho j) ht _ j)
    rw [score3,← eg,raw_as_bias,pureScore]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun j _ => r j)) (by norm_num))
  · obtain ⟨Z,hZ,h0,el⟩ := compress_omitted (X:=X) ht (by rw [show T*X=W from f];exact g) hd hm
    rw [show T*X=W from f] at el
    obtain ⟨ea,eb,ev,_⟩ := modes B V U
    exact (loss_bound eg ea eb ev hZ h0).trans_eq el

end
end Birrell.Decode.Cross
