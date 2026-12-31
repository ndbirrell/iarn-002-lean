module

public import Birrell.ClassRealAction
public import Birrell.ClassInvolution
public import Birrell.ClassEndpoint
public import Birrell.ClassDirections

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

/-- Signed response to question j on input i, without the prior. -/
def conditional (ρ : Fin 4 → Mat) (O : Fin 3 → Mat) (j : Fin 3) (i : Fin 4) : ℝ :=
  signD j i * (O j * ρ i).trace.re

private theorem positive_response (lo : 0 ≤ e) (hi : e < 1/2) (s : Paired e P A)
    {j : Fin 3} {F : Mat} (obs : BinaryObservable F)
    (pos : 0 < traceNorm (walsh (pureLetters A) j))
    (opt : (F*walsh (pureLetters A) j).trace.re = traceNorm (walsh (pureLetters A) j))
    (i : Fin 4) :
    4*signD j i*((Aᴴ*(F*A)) i i).re = traceNorm (walsh (pureLetters A) j) := by
  obtain ⟨V,hg⟩ := s.2.1
  obtain ⟨k,t,d⟩ := invol_formula_bias s.1 hg j ((paired_law lo hi.le s).2 j)
  obtain ⟨B,ob,op,v⟩ := normalized_action lo hi.le hg pos k t d
  have a := signed_hermitian A j
  have id := ((sign_optimal a obs).mp opt).trans ((sign_optimal a ob).mp op).symm
  rw [range_cancel s.1 hg lo hi pos F B id]
  exact v i

/-- A strengthening for the entire squared-bias sphere. Within each
question of nonzero bias the signed response is input independent. -/
theorem response_constant (lo : 0 ≤ e) (hi : e < 1/2)
    (ho : ∀ j, BinaryObservable (O j)) (s : SphereSeed e u ρ P O)
    (j : Fin 3) (nz : u j ≠ 0) (i : Fin 4) :
    conditional ρ O j i = u j := by
  obtain ⟨⟨A,h,a⟩,b,r⟩ := s
  have bj := b j
  rw [r,funext h] at bj
  have pos : 0 < traceNorm (walsh (pureLetters A) j) := bj ▸ abs_pos.mpr nz
  have t : (O j * walsh (pureLetters A) j).trace.re = u j := by
    rw [← funext h];exact congrFun r j
  have eq : ρ i = (4:ℂ) • pureLetters A i := by
    rw [← h,withPrior,smul_smul];norm_num
  rw [conditional,eq,Matrix.mul_smul,trace_smul,smul_eq_mul,column_response]
  norm_num [Complex.mul_re]
  rcases lt_or_gt_of_ne nz with hn|hp
  · have no : BinaryObservable (-O j) :=
      ⟨(ho j).1.neg,by rw [norm_neg];exact (ho j).2⟩
    rw [abs_of_neg hn] at bj
    have z := positive_response lo hi a no pos (by
      rw [neg_mul,trace_neg,Complex.neg_re,t,bj]) i
    rw [Matrix.neg_mul,Matrix.mul_neg,Matrix.neg_apply,Complex.neg_re] at z
    linarith only [z,bj]
  · rw [abs_of_pos hp] at bj
    linarith only [positive_response lo hi a (ho j) pos (t.trans bj) i,bj]

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {e : ℝ} {ρ : ∀ w, Fin 4 → M (d w) (d w)}
    {P : ∀ w, M (d w) (d w)} {O : ∀ w, Fin 3 → M (d w) (d w)}

theorem squared_responses (lo : 0 ≤ e) (lt : e < 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    ∀ᵐ w ∂μ, ∀ j, vector μ ρ O j ≠ 0 → ∀ i,
      conditional (ρ w) (O w) j i = vector μ ρ O j := by
  filter_upwards [g.1,squared_seeds lo lt g bd he] with w h s
  exact response_constant lo lt h.2.2.2 s

theorem positive_budget_responses (lo : 0 < e) (lt : e < 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    ∀ᵐ w ∂μ, ∀ j i, conditional (ρ w) (O w) j i = vector μ ρ O j := by
  have p := (signed_sphere lo.le lt g bd he).1.2
  filter_upwards [squared_responses lo.le lt g bd he] with w z
  intro j
  apply z j
  have y : 0 < 1-e := by linarith
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) (p j))

theorem twelve_responses (lo : 0 ≤ e) (lt : e < 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) (he : (∑ j, vector μ ρ O j)/3 = C e) :
    ∀ᵐ w ∂μ, ∀ j i, conditional (ρ w) (O w) j i = C e := by
  have m := (maximal_iff lo lt g bd).mp he
  have c : 0 < C e := Real.sqrt_pos.mpr (by unfold S; nlinarith)
  filter_upwards [g.1,m] with w h s
  exact fun j => response_constant lo lt h.2.2.2 s j c.ne'

end
end Birrell.Decode.Classify
