module

public import Birrell.ClassPlane
public import Birrell.ClassSign

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {ρ : Fin 4 → Matrix ι ι ℂ} {P A : Matrix ι ι ℂ}


variable {O : Fin 3 → Matrix ι ι ℂ}

/-- Fixed signs shared by the seeds. The product on the right tests
the action of the observable on the whole support of each letter. -/
def Perfect (b : Fin 3 → ℝ) (ρ : Fin 4 → Mat) (O : Fin 3 → Mat) :=
  ∀ j i, O j * ρ i = ((b j*signD j i:ℝ):ℂ) • ρ i

private theorem one_letter (h : Density A) (o : BinaryObservable P) :
    |(P*A).trace.re| ≤ 1 := by
  have neg : BinaryObservable (-P) := ⟨o.1.neg,by rw [norm_neg]; exact o.2⟩
  have a := trace_le_traceNorm h.1.isHermitian o.bounded
  have b := trace_le_traceNorm h.1.isHermitian neg.bounded
  have t : traceNorm A = 1 := by
    rw [traceNorm,CFC.abs_of_nonneg _ h.1.nonneg,h.2,Complex.one_re]
  rw [Matrix.neg_mul,trace_neg,Complex.neg_re] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem tight_letter (h : Density A) (o : BinaryObservable P)
    {u : ℝ} (hu : |u| = 1) (e : (P*A).trace.re=u) : P*A=(u:ℂ) • A := by
  have n : traceNorm A = 1 := by
    rw [traceNorm,CFC.abs_of_nonneg _ h.1.nonneg,h.2,Complex.one_re]
  rcases (le_total 0 u) with p|p
  · rw [abs_of_nonneg p] at hu
    have t := (sign_optimal h.1.isHermitian o).mp (e.trans (hu.trans n.symm))
    rw [t,hu,CFC.abs_of_nonneg _ h.1.nonneg,Complex.ofReal_one,one_smul]
  · rw [abs_of_nonpos p] at hu
    have neg : BinaryObservable (-P) := ⟨o.1.neg,by rw [norm_neg]; exact o.2⟩
    have t := (sign_optimal h.1.isHermitian neg).mp (by
      rw [Matrix.neg_mul,trace_neg,Complex.neg_re,e,hu,n])
    rw [Matrix.neg_mul,CFC.abs_of_nonneg _ h.1.nonneg] at t
    rw [show u = -1 by linarith]
    simpa using congrArg Neg.neg t

private theorem sign_abs (j : Fin 3) (i : Fin 4) : |signD j i| = 1 := by
  fin_cases j <;> fin_cases i <;> norm_num [signD]

theorem sign_square (j : Fin 3) (i : Fin 4) : signD j i * signD j i = 1 := by
  rw [← sq,← sq_abs,sign_abs,one_pow]

theorem as_average (ρ : Fin 4 → Mat) (O : Fin 3 → Mat) (j : Fin 3) :
    response (withPrior ρ) O j = (∑ i, signD j i*(O j*ρ i).trace.re)/4 := by
  fin_cases j <;>
    simp [response,walsh,withPrior,signD,Fin.sum_univ_four,Matrix.mul_add,Matrix.mul_sub,
      trace_add,trace_sub,trace_smul,Complex.mul_re] <;> ring

theorem response_le_one (hd : ∀ i, Density (ρ i)) (ho : ∀ j, BinaryObservable (O j)) (j : Fin 3) :
    |response (withPrior ρ) O j| ≤ 1 := by
  rw [as_average,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num)]
  have m (i) (_ : i ∈ Finset.univ) : |signD j i*(O j*ρ i).trace.re| ≤ 1 := by
    rw [abs_mul,sign_abs,one_mul]
    exact one_letter (hd i) (ho j)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum m).trans ?_)
  norm_num

theorem perfect_iff (hd : ∀ i, Density (ρ i)) (ho : ∀ j, BinaryObservable (O j))
    {b : Fin 3 → ℝ} (sb : ∀ j, |b j|=1) :
    response (withPrior ρ) O = b ↔ Perfect b ρ O := by
  constructor
  · intro h j i
    let f := fun k => signD j k*(O j*ρ k).trace.re
    have e : (∑ k, f k)/4=b j := (as_average ρ O j).symm.trans (congrFun h j)
    have m (k) (_ : k ∈ Finset.univ) : 0 ≤ 1-b j*f k := by
      apply sub_nonneg.mpr
      refine (le_abs_self _).trans ?_
      unfold f
      rw [abs_mul,sb,one_mul,abs_mul,sign_abs,one_mul]
      exact one_letter (hd k) (ho j)
    have q : b j*b j=1 := by rw [← sq,← sq_abs,sb,one_pow]
    have total : (∑ k, (1-b j*f k))=0 := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,show ∑ k,f k=4*b j by linarith]
      norm_num
      linarith
    have r := (Finset.sum_eq_zero_iff_of_nonneg m).mp total i (Finset.mem_univ _)
    have z : f i=b j := by
      linear_combination -(b j)*r - f i*q
    apply tight_letter (hd i) (ho j)
    · rw [abs_mul,sb,sign_abs,one_mul]
    · unfold f at z
      linear_combination signD j i*z - (O j*ρ i).trace.re*sign_square j i
  · intro h
    funext j
    rw [as_average]
    have m (i) : signD j i*(O j*ρ i).trace.re = b j := by
      rw [h j i,trace_smul,smul_eq_mul,(hd i).2,mul_one,Complex.ofReal_re]
      linear_combination b j*sign_square j i
    simp only [m,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

private theorem opposite (i l : Fin 4) (ne : i ≠ l) : ∃ j, signD j i ≠ signD j l := by
  fin_cases i <;> fin_cases l <;>
    first | contradiction | (refine ⟨0,?_⟩; norm_num [signD]; done) | exact ⟨1,by norm_num [signD]⟩

theorem perfect_orth (hd : ∀ i, Density (ρ i)) (ho : ∀ j, BinaryObservable (O j))
    {b : Fin 3 → ℝ} (sb : ∀ j, |b j|=1) (h : Perfect b ρ O) :
    ∀ i l, i ≠ l → ρ i * ρ l=0 := by
  intro i l ne
  obtain ⟨j,s⟩ := opposite i l ne
  have nz : b j ≠ 0 := by intro z; have := sb j; rw [z, abs_zero] at this; norm_num at this
  have e := congrArg Matrix.conjTranspose (h j i)
  rw [conjTranspose_mul,(hd i).1.isHermitian.eq,(ho j).1.eq,conjTranspose_smul,
    (hd i).1.isHermitian.eq,Complex.star_def,Complex.conj_ofReal] at e
  have t : (((b j*signD j i:ℝ):ℂ)-((b j*signD j l:ℝ):ℂ)) • (ρ i * ρ l) = 0 := by
    rw [sub_smul,← Matrix.smul_mul,← Matrix.mul_smul,← e,← h j l,Matrix.mul_assoc,sub_self]
  apply (smul_eq_zero.mp t).resolve_left
  apply sub_ne_zero.mpr
  exact_mod_cast (mul_right_injective₀ nz).ne s

end
end Birrell.Decode.Classify

