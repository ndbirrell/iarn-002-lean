module

public import Birrell.ClassPlaneSpec

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {ρ : Fin 4 → Matrix ι ι ℂ} {P A : Matrix ι ι ℂ}

private theorem single_column (h : Density A) (hr : A.rank = 1) :
    ∃ x : ι → ℂ, (∑ i, Complex.normSq (x i)) = 1/4 ∧
      ∀ i j, ((1/4 : ℂ) • A) i j = x i * star (x j) := by
  classical
  let V := h.1.isHermitian.eigenvectorUnitary
  let d := h.1.isHermitian.eigenvalues
  have e : A = spectralMat V d := spectral_rep h.1.isHermitian
  have s : ∑ i, d i = 1 := by
    have t := h.2
    rw [e,spectral_trace] at t
    simpa using congrArg Complex.re t
  have r : (Matrix.diagonal (fun i => (d i:ℂ))).rank ≤ 1 := by
    have ed : (V:Mat)ᴴ * A * (V:Mat) = Matrix.diagonal (fun i => (d i:ℂ)) :=
      spectral_diag h.1.isHermitian
    rw [← ed]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans_eq hr)
  rw [rank_diagonal,Fintype.card_subtype] at r
  obtain ⟨k,ne⟩ : ∃ k, d k ≠ 0 := by
    by_contra! z
    simp [z] at s
  have others (j) (_ : j ∈ Finset.univ) (hjk : j ≠ k) : d j = 0 := by
    by_contra hj
    exact hjk (Finset.card_le_one.mp r j (by simp [hj]) k (by simp [ne]))
  have top : d k = 1 := (Finset.sum_eq_single_of_mem k (Finset.mem_univ _) others).symm.trans s
  let X := (1/2:ℂ) • (V : Mat)
  refine ⟨fun i => X i k,?_,?_⟩
  · have gram : Xᴴ * X = (1/4 : ℂ) • (1 : Mat) := by
      unfold X
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show (V:Mat)ᴴ * (V:Mat) = 1 from V.property.1]
      norm_num
    have z := congrArg (fun B : Mat => (B k k).re) gram
    simpa [Matrix.mul_apply, Complex.star_def, Complex.re_sum,
      ← Complex.normSq_eq_conj_mul_self] using z
  · intro i j
    rw [e,spectralMat,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.sum_eq_single_of_mem k
      (Finset.mem_univ _)]
    · simp [X,top]
      ring
    · intro l hl ne
      simp [others l hl ne]

/-- All four density matrices have rank one iff they are outer products
of four columns weighted by the uniform prior. -/
theorem tuple_iff (hd : ∀ i, Density (ρ i)) :
    (∀ i,(ρ i).rank=1) ↔ ∃ A : Matrix ι (Fin 4) ℂ, WeightedFour A ∧
      ∀ i, withPrior ρ i = pureLetters A i := by
  constructor
  · intro r
    choose x hx he using fun i => single_column (hd i) (r i)
    refine ⟨Matrix.of fun j i => x i j, hx,?_⟩
    intro i
    ext j k : 2
    exact he i j k
  · rintro ⟨W,hw,f⟩ i
    apply pure_rank (hd i)
    have e : ρ i = (4:ℂ) • pureLetters W i := by
      rw [← f,withPrior,smul_smul]
      norm_num
    have z := ray_pin (1:Mat) W i
    rw [Matrix.mul_one,Matrix.mul_one,diag_weighted.mp hw i] at z
    rw [e,Matrix.smul_mul,Matrix.mul_smul,z,smul_smul,smul_smul]
    norm_num

end
end Birrell.Decode.Classify

