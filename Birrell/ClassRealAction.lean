module

public import Birrell.ClassMixed
public import Birrell.ClassSigns

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local notation "Cols" => Matrix ι (Fin 4) ℂ
variable {P : Matrix ι ι ℂ} {O : Fin 3 → Matrix ι ι ℂ} {ρ : Fin 4 → Matrix ι ι ℂ}
    {A : Matrix ι (Fin 4) ℂ} {e : ℝ} {u : Fin 3 → ℝ}

/-- A Gram-preserving involution of the column coefficients acts on the
physical columns by a Hermitian contraction, even for a singular Gram. -/
theorem implement {V : unitary (M 4 4)} {K : M 4 4}
    (lo : 0 ≤ e) (hi : e ≤ 1/2) (hg : Aᴴ*A = spectralMat V (spec e 0 0))
    (hk : Kᴴ*(Aᴴ*A)=(Aᴴ*A)*K) (hk2 : K*K=1) :
    ∃ F : Mat, BinaryObservable F ∧ F*A = A*K := by
  have ord : Ordered e 0 0 := ⟨lo,hi,le_rfl,le_rfl,lo,by linarith⟩
  let X := A*K
  have f : Xᴴ*X=spectralMat V (spec e 0 0) := by
    unfold X
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Kᴴ,hk,
      Matrix.mul_assoc,hk2,Matrix.mul_one,hg]
  obtain ⟨T,ht,ta,at'⟩ := transport ord.nn hg
  obtain ⟨U,hu,ux,xu⟩ := transport ord.nn f
  let L := U*Tᴴ
  have la : L*A=X := by rw [show L=U*Tᴴ from rfl,Matrix.mul_assoc,at',ux]
  have lx : Lᴴ*X=A := by
    rw [show L=U*Tᴴ from rfl,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,xu,ta]
  have al : Lᴴ*A=X := by
    have v := congrArg (fun R : Cols => R*K) lx
    dsimp only [X] at v
    rw [Matrix.mul_assoc,Matrix.mul_assoc A K,hk2,Matrix.mul_one] at v
    exact v
  have n : ‖L‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul hu ht (norm_nonneg _) zero_le_one).trans (by norm_num)
  refine ⟨(1/2:ℂ) • (L+Lᴴ),⟨?_,?_⟩,?_⟩
  · rw [IsHermitian]
    simp [add_comm]
  · rw [norm_smul]
    have z : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by norm_num
    rw [z]
    have y := norm_add_le L Lᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at y
    linarith
  · rw [Matrix.smul_mul,Matrix.add_mul,la,al,← two_smul ℂ]
    norm_num [smul_smul,X]

omit [DecidableEq ι] in
theorem column_response (A : Cols) (F : Mat) (i : Fin 4) :
    (F * pureLetters A i).trace = (Aᴴ*(F*A)) i i := by
  rw [ray_outer,← Matrix.mul_assoc,trace_mul_comm]
  simp [Matrix.trace,Matrix.mul_apply,ray]

omit [DecidableEq ι] in
theorem conditional_sum (A : Cols) (F : Mat) (j : Fin 3) :
    (F * walsh (pureLetters A) j).trace.re =
      ∑ i, signD j i * ((Aᴴ*(F*A)) i i).re := by
  simp_rw [← column_response]
  fin_cases j <;>
    simp [walsh,signD,Fin.sum_univ_four,Matrix.mul_add,Matrix.mul_sub,
      trace_add,trace_sub] <;> ring

theorem normalized_action {V : unitary (M 4 4)} {K : M 4 4} {β : ℝ} {j : Fin 3}
    (lo : 0 ≤ e) (hi : e ≤ 1/2) (hg : Aᴴ*A = spectralMat V (spec e 0 0))
    (bp : 0 < β) (hk : Kᴴ*(Aᴴ*A)=(Aᴴ*A)*K) (hk2 : K*K=(((β/2)^2:ℝ):ℂ) • (1:M 4 4))
    (diag : ∀ i, ((Aᴴ*A)*K) i i = (((β^2)*signD j i/8:ℝ):ℂ)) :
    ∃ F : Mat, BinaryObservable F ∧ (F*walsh (pureLetters A) j).trace.re=β ∧
      ∀ i, 4*signD j i*((Aᴴ*(F*A)) i i).re=β := by
  let r : ℝ := 2/β
  have nv : β ≠ 0 := bp.ne'
  have id : (r:ℂ)*r*↑((β/2)^2:ℝ)=1 := by
    exact_mod_cast (show r*r*(β/2)^2=1 by unfold r; field_simp)
  obtain ⟨F,ho,act⟩ := implement (K:=(r:ℂ) • K) lo hi hg
    (by rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hk];simp)
    (by rw [Matrix.smul_mul,Matrix.mul_smul,hk2,smul_smul,smul_smul,id,one_smul])
  have d (i) : 4*signD j i*((Aᴴ*(F*A)) i i).re=β := by
    have t : signD j i * signD j i = 1 := by
      fin_cases j <;> fin_cases i <;> norm_num [signD]
    rw [act,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,
      Matrix.smul_apply,smul_eq_mul,diag,← Complex.ofReal_mul,Complex.ofReal_re]
    unfold r
    field_simp
    nlinarith only [t]
  refine ⟨F,ho,?_,d⟩
  rw [conditional_sum,Fin.sum_univ_four]
  linarith only [d 0,d 1,d 2,d 3]

end
end Birrell.Decode.Classify
