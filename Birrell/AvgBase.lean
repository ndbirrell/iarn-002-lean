module

public import Birrell.ExModel

/-! Paper 1. The four leakage populations are recorded before averaging.
The three signed responses and total exclusion loss are kept separately. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

abbrev Leakage := Fin 4 → ℝ
abbrev Bias := Fin 3 → ℝ
abbrev Outcome := Leakage × Bias × ℝ

def leaks {d : ℕ} (P : M d d) (ρ : Fin 4 → M d d) (i : Fin 4) :=
  1-(P*ρ i).trace.re

def cost (t : Leakage) : ℝ := (∑ i, t i)/4
def probability (v : Bias) : ℝ := 1/2 + (∑ j, v j)/6

/-- A POVM whose nonzero effects are contained in a set of at most n labels. -/
def outputs {d : ℕ} (n : ℕ) (D : Fin 4 → M d d) :=
  (∀ i, (D i).PosSemidef) ∧ (∑ i,D i) = 1 ∧
  ∃ s : Finset (Fin 4), s.card ≤ n ∧ ∀ i ∉ s, D i = 0

def records (d k : ℕ) : Set Outcome :=
  {z | ∃ (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ outputs k D ∧
    z = (leaks P ρ,response (withPrior ρ) O,matchLoss ρ D)}

theorem cost_leaks {d : ℕ} (P : M d d) (ρ : Fin 4 → M d d) :
    cost (leaks P ρ) = paperCost P ρ := by
  simp only [cost,leaks,Finset.sum_sub_distrib,paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem trace_leak {d : ℕ} (P : M d d) {ρ : Fin 4 → M d d} (h : ∀ i, Density (ρ i)) (i) :
    leaks P ρ i = ((1-P)*ρ i).trace.re := by
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,(h i).2,Complex.sub_re,Complex.one_re]
  rfl

end
end Birrell.Decode.PerInput
