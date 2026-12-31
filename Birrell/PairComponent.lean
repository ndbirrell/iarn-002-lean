module

public import Birrell.PairBase
public import Birrell.PairNorm
public import Birrell.PairShape

/-! The binary equality case fixes the loss on every distinct pair.
The endpoint proof permits higher-rank states. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {ρ : Fin 4 → M d d} {P : M d d} {O : Fin 3 → M d d} {e : ℝ}
    {i j : Fin 4}

theorem pure_pair (hρ : ∀ a, Density (ρ a)) (hij : i ≠ j)
    (hi : Lat.Ray (ρ i)) (hj : Lat.Ray (ρ j)) :
    IsLeast {l : ℝ | ∃ D, Selected i j D ∧ l = matchLoss ρ D}
      (1 - Real.sqrt (1-(ρ i * ρ j).trace.re)) := by
  have h := pair_min hρ hij
  rwa [pure_norm hi hj,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

theorem orthogonal_pair (hρ : ∀ a, Density (ρ a)) (hij : i ≠ j) (h : ρ i * ρ j = 0) :
    IsLeast {l : ℝ | ∃ D, Selected i j D ∧ l = matchLoss ρ D} 0 := by
  have b := pair_min hρ hij
  rw [orthogonal_norm (hρ i) (hρ j) h] at b
  norm_num at b
  exact b

theorem endpoint_perfect (hρ : ∀ a, Density (ρ a)) (ho : ∀ j, BinaryObservable (O j))
    (h : success O ρ = 1) (hij : i ≠ j) :
    ∃ D, Selected i j D ∧ matchLoss ρ D = 0 := by
  obtain ⟨D,hd,hl⟩ := (orthogonal_pair hρ hij (endpoint_shape hρ ho h i j hij)).1
  exact ⟨D,hd,hl.symm⟩

/-- Vanishing slack is the equality condition forced almost surely by a
strategy at the binary ceiling. No individual mean-cost cap is assumed. -/
theorem pair_formula (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hρ : ∀ a, Density (ρ a)) (hp : IsStarProjection P) (hr : P.rank = 2)
    (ho : ∀ j, BinaryObservable (O j))
    (hz : slack e (paperCost P ρ) (success O ρ) = 0) (hij : i ≠ j) :
    1 - traceNorm (ρ i - ρ j)/2 = L2 e := by
  rcases hi.eq_or_lt with rfl|lt
  · have he : success O ρ = 1 := by
      norm_num [slack,C,R,S] at hz
      linarith
    rw [orthogonal_norm (hρ i) (hρ j) (endpoint_shape hρ ho he i j hij),L2_zero]
    norm_num
  · obtain ⟨h,hx⟩ := below_shape lo lt hρ hp hr ho hz
    rw [pure_norm (h i) (h j),hx i j hij,L2,targetH_sq]
    ring

theorem fixed_pair (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hρ : ∀ a, Density (ρ a)) (hp : IsStarProjection P) (hr : P.rank = 2)
    (ho : ∀ j, BinaryObservable (O j))
    (hz : slack e (paperCost P ρ) (success O ρ) = 0) (hij : i ≠ j) :
    IsLeast {l : ℝ | ∃ D, Selected i j D ∧ l = matchLoss ρ D} (L2 e) := by
  rw [← pair_formula lo hi hρ hp hr ho hz hij]
  exact pair_min hρ hij

theorem component_min (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hρ : ∀ a, Density (ρ a)) (hp : IsStarProjection P) (hr : P.rank = 2)
    (ho : ∀ j, BinaryObservable (O j))
    (hz : slack e (paperCost P ρ) (success O ρ) = 0) :
    IsLeast (losses 2 ρ) (L2 e) :=
  two_least hρ fun _ _ hij => pair_formula lo hi hρ hp hr ho hz hij

end
end Birrell.Decode.Few
