module

public import Birrell.ClassExample
public import Birrell.ClassSphere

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

/-- Under either budget the signs are fixed over the entire probability
space. The operator equations specify their action on each support. -/
theorem endpoint_squared (g : Game μ ρ P O) (bd : Allowed μ ρ P (1/2)) :
    (∑ j, (vector μ ρ O j)^2) = S (1/2) ↔
    ∃ b : Fin 3 → ℝ, (∀ j, |b j|=1) ∧ ∀ᵐ w ∂μ, Perfect b (ρ w) (O w) := by
  constructor
  · intro he
    have z := seed_tight (by norm_num) le_rfl g bd he
    have one (j) : |vector μ ρ O j|=1 := by
      obtain ⟨w,h,u⟩ := (g.1.and z).exists
      have b (k) : |vector μ ρ O k| ≤ 1 :=
        u.2 ▸ response_le_one h.1 h.2.2.2 k
      have sq (k) (_ : k ∈ Finset.univ) : 0 ≤ 1-(vector μ ρ O k)^2 := by
        have r := pow_le_pow_left₀ (abs_nonneg _) (b k) 2
        rw [sq_abs,one_pow] at r
        exact sub_nonneg.mpr r
      have r : ∑ k, (1-(vector μ ρ O k)^2) = 0 := by
        rw [Finset.sum_sub_distrib,he];norm_num [S]
      apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs,one_pow]
      exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg sq).mp r j (Finset.mem_univ j))).symm
    refine ⟨_,one,?_⟩
    filter_upwards [g.1,z] with w h u
    exact (perfect_iff h.1 h.2.2.2 one).mp u.2
  · rintro ⟨b,one,h⟩
    have r : vector μ ρ O = b := by
      apply vector_of_constant
      filter_upwards [g.1,h] with w a pw
      exact (perfect_iff a.1 a.2.2.2 one).mpr pw
    have sq (j) : (b j)^2=1 := by rw [← sq_abs,one,one_pow]
    rw [r]
    norm_num [S,sq]

theorem endpoint_maximal (g : Game μ ρ P O) (bd : Allowed μ ρ P (1/2)) :
    (∑ j, vector μ ρ O j)/3 = C (1/2) ↔
    ∀ᵐ w ∂μ, Perfect (fun _ => 1) (ρ w) (O w) := by
  have h : C (1/2)=1 := by norm_num [C,S]
  have n : ∀ j : Fin 3, |(fun _ => (1:ℝ)) j|=1 := by simp
  rw [mean_vector (by norm_num) le_rfl g bd,h]
  constructor
  · intro r
    have z : ∑ j, (vector μ ρ O j)^2 = S (1/2) := by rw [r];norm_num [S]
    filter_upwards [g.1,seed_tight (by norm_num) le_rfl g bd z] with w a u
    exact (perfect_iff a.1 a.2.2.2 n).mp (u.2.trans r)
  · intro t
    apply vector_of_constant
    filter_upwards [g.1,t] with w a u
    exact (perfect_iff a.1 a.2.2.2 n).mpr u

/-- Orthogonality implies leakage at least one half on each seed. This
forces equality almost surely under the expected budget. -/
theorem endpoint_plane (g : Game μ ρ P O) (bd : Allowed μ ρ P (1/2))
    (eq : ∑ j, (vector μ ρ O j)^2 = S (1/2)) :
    ∀ᵐ w ∂μ, (∀ i j, i ≠ j → ρ w i * ρ w j = 0) ∧ paperCost (P w) (ρ w) = 1/2 ∧
      (∑ i ∈ pureLettersSet (ρ w), ρ w i)*P w = P w ∧
      2 ≤ (pureLettersSet (ρ w)).card := by
  obtain ⟨b,s,h⟩ := (endpoint_squared g bd).mp eq
  have orth : ∀ᵐ w ∂μ, ∀ i j, i ≠ j → ρ w i * ρ w j = 0 := by
    filter_upwards [g.1,h] with w a p
    exact perfect_orth a.1 a.2.2.2 s p
  have n : 0 ≤ᵐ[μ] (fun w => paperCost (P w) (ρ w)-1/2) := by
    filter_upwards [g.1,orth] with w a t
    exact sub_nonneg.mpr (endpoint_cost a.1 t a.2.1 a.2.2.1)
  have q := g.2.2
  have c := integrable_const (μ:=μ) ((1:ℝ)/2)
  have z := (integral_eq_zero_iff_of_nonneg_ae n (q.sub c)).mp (by
    refine le_antisymm ?_ (integral_nonneg_of_ae n)
    rw [integral_sub q c]
    simpa using sub_nonpos.mpr (average_cost g bd))
  filter_upwards [g.1,orth,z] with w a t e
  have r : paperCost (P w) (ρ w) = 1/2 := sub_eq_zero.mp e
  exact ⟨t,r,(mean_plane_iff a.1 t a.2.1 a.2.2.1).mp r.le⟩

theorem endpoint_caps (g : Game μ ρ P O) (bd : Caps μ ρ P (1/2))
    (eq : ∑ j, (vector μ ρ O j)^2 = S (1/2)) :
    ∀ᵐ w ∂μ, (∀ i j, i ≠ j → ρ w i * ρ w j = 0) ∧
      ∀ i, (ρ w i).rank=1 ∧ (P w * ρ w i).trace.re=1/2 := by
  filter_upwards [g.1,bd,endpoint_plane g (Or.inr bd) eq] with w a c h
  exact ⟨h.1,(cap_plane_iff a.1 h.1 a.2.1 a.2.2.1).mp c⟩

end
end Birrell.Decode.Classify
