module

public import Birrell.ClassSphere

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


/-- Precisely the allowed signed directions on the bounding sphere. -/
def Direction (e : ℝ) (b : Fin 3 → ℝ) :=
  (∑ j, (b j)^2) = S e ∧ ∀ j, 2*Real.sqrt (e*(1-e)) ≤ |b j|

/-- Deterministic realization with separate equality on all four caps. -/
def Realized (e : ℝ) (b : Fin 3 → ℝ) :=
  ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (O : Fin 3 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank=2 ∧
      (∀ i, 1-(P*ρ i).trace.re=e) ∧ (∀ j, BinaryObservable (O j)) ∧
      response (withPrior ρ) O = b

theorem realize_direction {e : ℝ} {b : Fin 3 → ℝ} (lo : 0 ≤ e) (lt : e < 1/2)
    (s : Direction e b) : Realized e b := by
  have he : 0 ≤ e*(1-e) := mul_nonneg lo (by linarith)
  let w := fun j => ((b j)^2-4*(1-e)*e)/(1-2*e)^2
  have dd : 0 < (1-2*e)^2 := sq_pos_of_ne_zero (by linarith)
  have hw (j) : 0 ≤ w j := by
    have a := pow_le_pow_left₀ (by positivity) (s.2 j) 2
    rw [sq_abs,mul_pow,Real.sq_sqrt he] at a
    exact div_nonneg (by linarith) dd.le
  have e1 (j) : (1-2*e)^2*w j=(b j)^2-4*(1-e)*e := mul_div_cancel₀ _ dd.ne'
  have sw : ∑ j, w j = 1 := by
    apply mul_left_cancel₀ dd.ne'
    rw [Finset.mul_sum]
    simp only [e1,Fin.sum_univ_three]
    have k := s.1
    rw [Fin.sum_univ_three,S] at k
    linarith
  obtain ⟨A,P,_,ha,_,hp,hr,hc,_,_,hw'⟩ := lemma2_converse lo lt.le w hw sw
  choose O h using column_sign A
  have d (j) : bias A j = |b j| := by
    apply (sq_eq_sq₀ (bias_nn A _) (abs_nonneg _)).mp
    rw [sq_abs,(hw' j).1,e1];ring
  let F := fun j => if b j < 0 then -O j else O j
  refine ⟨letters4 A,P,F,fun i => (letters4_pure (diag_weighted.mp ha) i).1,
    hp,hr,hc,?_,?_⟩
  · intro j
    unfold F
    split
    · exact ⟨(h j).observable.1.neg,by rw [norm_neg];exact (h j).observable.2⟩
    · exact (h j).observable
  · rw [letters4_prior]
    funext j
    rw [response]
    have p : (O j * walsh (colOuter A A) j).trace.re = |b j| :=
      (h j).optimal.trans (d j)
    unfold F
    split
    · rename_i n
      rw [neg_mul,trace_neg,Complex.neg_re,p,abs_of_neg n,neg_neg]
    · rename_i n
      rw [p,abs_of_nonneg (not_lt.mp n)]

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {e : ℝ} {ρ : ∀ w, Fin 4 → M (d w) (d w)}
    {P : ∀ w, M (d w) (d w)} {O : ∀ w, Fin 3 → M (d w) (d w)}

/-- Necessity for shared seeds in varying dimensions, paired with a
single four-dimensional witness for every direction. -/
theorem signed_sphere (lo : 0 ≤ e) (lt : e < 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    Direction e (vector μ ρ O) ∧ Realized e (vector μ ρ O) := by
  obtain ⟨_,h⟩ := (squared_seeds lo lt g bd he).exists
  exact ⟨law lo lt.le h,realize_direction lo lt (law lo lt.le h)⟩

theorem directions_iff {b : Fin 3 → ℝ} (lo : 0 ≤ e) (lt : e < 1/2) :
    (Realized e b ∧ ∑ j, (b j)^2 = S e) ↔ Direction e b := by
  refine ⟨?_,fun h => ⟨realize_direction lo lt h,h.1⟩⟩
  rintro ⟨⟨R,Q,F,hd,hp,hr,hc,ho,rfl⟩,hb⟩
  let μ₀ := Measure.dirac ()
  have h₀ : Game (d:=fun _ : Unit => 4) μ₀ (fun _ => R) (fun _ => Q) (fun _ => F) :=
    ⟨Eventually.of_forall fun _ => ⟨hd,hp,hr,ho⟩,fun _ => integrable_const _,integrable_const _⟩
  have h₁ : Allowed (d:=fun _ : Unit => 4) μ₀ (fun _ => R) (fun _ => Q) e :=
    Or.inr (Eventually.of_forall fun _ i => (hc i).le)
  have t : vector (d:=fun _ : Unit => 4) μ₀ (fun _ => R) (fun _ => F) =
      response (withPrior R) F := vector_of_constant (Eventually.of_forall fun _ => rfl)
  have h := (signed_sphere lo lt h₀ h₁ (by rw [t]; exact hb)).1
  rwa [t] at h

end
end Birrell.Decode.Classify
