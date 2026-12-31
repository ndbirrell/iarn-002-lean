module

public import Birrell.ClassOriginal
public import Birrell.ClassCyc

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {e : ℝ} {ρ : ∀ w, Fin 4 → M (d w) (d w)}
    {P : ∀ w, M (d w) (d w)} {O : ∀ w, Fin 3 → M (d w) (d w)}

/-- The squared equality classification on the original strategy. The
one vector b is common to all seeds outside a single null set. -/
theorem theorem1_squared (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e) :
    (∑ j, (vector μ ρ O j)^2) = S e ↔
      ∃ b, ∀ᵐ w ∂μ, Conditions e b (ρ w) (P w) (O w) := by
  rw [squared_iff lo lt g bd]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    filter_upwards [g.1,h] with w a s
    exact (seed_iff lo lt a.1 a.2.1 a.2.2.1).mp s
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    filter_upwards [g.1,h] with w a s
    exact (seed_iff lo lt a.1 a.2.1 a.2.2.1).mpr s

theorem theorem1_mean (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e) :
    (∑ j, vector μ ρ O j)/3 = C e ↔
      ∀ᵐ w ∂μ, Conditions e (fun _ => C e) (ρ w) (P w) (O w) := by
  rw [maximal_iff lo lt g bd]
  constructor
  · intro h
    filter_upwards [g.1,h] with w a s
    exact (seed_iff lo lt a.1 a.2.1 a.2.2.1).mp s
  · intro h
    filter_upwards [g.1,h] with w a s
    exact (seed_iff lo lt a.1 a.2.1 a.2.2.1).mpr s

theorem theorem1_population (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e)
    (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    ∀ᵐ w ∂μ, (∀ i, 1-(P w*ρ w i).trace.re = e) ∧
      ∀ Q : M (d w) (d w), IsStarProjection Q → Q.rank ≤ 2 →
        e ≤ paperCost Q (ρ w) ∧ (paperCost Q (ρ w)=e ↔ Q=P w) := by
  filter_upwards [g.1,squared_seeds lo lt g bd he] with w a s
  exact populations lo lt a.2.1 a.2.2.1 s

/-- A test for maximum mean using the twelve signed conditional
responses alone, including the perfect-decoding endpoint. -/
theorem theorem1_responses (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e) :
    (∑ j, vector μ ρ O j)/3 = C e ↔
      ∀ᵐ w ∂μ, ∀ j i, conditional (ρ w) (O w) j i = C e := by
  constructor
  · intro he
    rcases hi.eq_or_lt with rfl | lt
    · filter_upwards [g.1,(endpoint_maximal g bd).mp he] with w a s
      intro j i
      rw [conditional,s j i,trace_smul,(a.1 i).2,smul_eq_mul,mul_one,Complex.ofReal_re,one_mul,
        sign_square]
      norm_num [C,S]
    · exact twelve_responses lo lt g bd he
  · intro h
    apply (mean_vector lo hi g bd).mpr
    apply vector_of_constant
    filter_upwards [h] with w r
    funext j
    rw [as_average]
    change (∑ i, conditional (ρ w) (O w) j i)/4 = C e
    simp [r]

end
end Birrell.Decode.Classify
