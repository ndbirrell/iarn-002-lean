module

public import Birrell.ClassMixed
public import Birrell.ClassAverage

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

theorem law (lo : 0 ≤ e) (hi : e ≤ 1/2) (s : SphereSeed e u ρ P O) :
    (∑ j, (u j)^2) = S e ∧ ∀ j, 2*Real.sqrt (e*(1-e)) ≤ |u j| := by
  obtain ⟨⟨A,f,a⟩,b,rfl⟩ := s
  obtain ⟨t,m⟩ := paired_law lo hi a
  have z (j) : (response (withPrior ρ) O j)^2 = traceNorm (walsh (pureLetters A) j)^2 := by
    rw [← sq_abs,b j,funext f]
  refine ⟨by simp_rw [z]; exact t,?_⟩
  intro j
  have k := m j 0 j.succ (by fin_cases j <;> decide) (by fin_cases j <;> rfl)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,z,mul_pow,Real.sq_sqrt (mul_nonneg lo (by linarith))]
  linarith [Complex.normSq_nonneg ((Aᴴ*A) 0 j.succ)]

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {e : ℝ} {ρ : ∀ w, Fin 4 → M (d w) (d w)}
    {P : ∀ w, M (d w) (d w)} {O : ∀ w, Fin 3 → M (d w) (d w)}

/-- Paper 1, equality in the squared bound for the original (possibly
mixed) strategy. All signed biases are constant almost surely. -/
theorem squared_iff (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e) :
    (∑ j, (vector μ ρ O j)^2) = S e ↔
      ∃ b, ∀ᵐ w ∂μ, SphereSeed e b (ρ w) (P w) (O w) := by
  constructor
  · intro he
    refine ⟨vector μ ρ O,?_⟩
    filter_upwards [g.1,seed_tight lo lt.le g bd he] with w h z
    obtain ⟨A,f,a,_⟩ := mixed_paired lo lt.le h.2.1 h.2.2.1.le h.2.2.2 h.1 _ lt z.1
    refine ⟨⟨A,f,a⟩,?_,z.2⟩
    unfold Best
    rw [funext f]
    refine paired_best lo lt.le h.2.2.2 a ?_
    rw [← funext f,z.2,he]
  · rintro ⟨b,h⟩
    have t : vector μ ρ O = b := vector_of_constant (h.mono (fun _ a => a.2.2))
    obtain ⟨w,hw⟩ := h.exists
    rw [t]
    exact (law lo lt.le hw).1

theorem squared_seeds (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e)
    (he : (∑ j, (vector μ ρ O j)^2) = S e) :
    ∀ᵐ w ∂μ, SphereSeed e (vector μ ρ O) (ρ w) (P w) (O w) := by
  obtain ⟨b,h⟩ := (squared_iff lo lt g bd).mp he
  rw [show vector μ ρ O = b from vector_of_constant (h.mono fun _ a => a.2.2)]
  exact h

theorem mean_vector (lo : 0 ≤ e) (hi : e ≤ 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) :
    (∑ j, vector μ ρ O j)/3 = C e ↔ vector μ ρ O = fun _ => C e := by
  constructor
  · intro he
    have upper : ∑ j, (vector μ ρ O j)^2 ≤ S e :=
      (theorem1 lo hi ρ P O g.1 g.2.1 g.2.2 bd).1
    let b := vector μ ρ O
    have z : ∑ j, (b j-C e)^2 = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      unfold b
      simp only [Fin.sum_univ_three] at he upper ⊢
      linarith only [upper,C_sq lo hi,congrArg (fun x => C e*x) he]
    funext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z j (Finset.mem_univ j)))
  · intro h
    rw [h];simp

theorem maximal_iff (lo : 0 ≤ e) (lt : e < 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) :
    (∑ j, vector μ ρ O j)/3 = C e ↔
      ∀ᵐ w ∂μ, SphereSeed e (fun _ => C e) (ρ w) (P w) (O w) := by
  rw [mean_vector lo lt.le g bd]
  constructor
  · intro t
    have z : ∑ j, (vector μ ρ O j)^2 = S e := by
      rw [t,Fin.sum_univ_three]
      linarith [C_sq lo lt.le]
    simpa only [t] using squared_seeds lo lt g bd z
  · intro h
    exact vector_of_constant (h.mono fun _ a => a.2.2)

end
end Birrell.Decode.Classify
