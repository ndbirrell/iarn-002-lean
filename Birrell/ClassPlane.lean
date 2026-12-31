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

/-- The idempotence test for a pure letter agrees with rank one. -/
theorem pure_iff_rank (h : Density A) : A*A = A ↔ A.rank = 1 := by
  refine ⟨pure_rank h,?_⟩
  intro hr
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
  rw [e,spectral_mul]
  apply congrArg (spectralMat V)
  funext i
  by_cases ne : d i = 0
  · simp [ne]
  have l : d i = 1 := by
    rw [← s]
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_).symm
    intro j _ hji
    by_contra hj
    exact hji (Finset.card_le_one.mp r j (by simp [hj]) i (by simp [ne]))
  simp [l]

/-- The mean constraint forces the plane to be supported by at least
two pure letters at perfect decoding. -/
theorem mean_plane_iff (hd : ∀ i, Density (ρ i))
    (orth : ∀ i j, i ≠ j → ρ i * ρ j = 0) (hp : IsStarProjection P) (hr : P.rank = 2) :
    paperCost P ρ ≤ 1/2 ↔ (∑ i ∈ pureLettersSet ρ, ρ i)*P = P ∧
      2 ≤ (pureLettersSet ρ).card := by
  rw [← endpoint_mean hd orth hp hr]
  exact ⟨fun h => let e := le_antisymm h (endpoint_cost hd orth hp hr)
                  ⟨e, endpoint_count hd orth hp hr e⟩, fun h => h.1.le⟩

theorem cap_plane_iff (hd : ∀ i, Density (ρ i))
    (orth : ∀ i j, i ≠ j → ρ i * ρ j = 0) (hp : IsStarProjection P) (hr : P.rank = 2) :
    (∀ i, 1-(P*ρ i).trace.re ≤ 1/2) ↔
      ∀ i, (ρ i).rank = 1 ∧ (P*ρ i).trace.re=1/2 := by
  refine ⟨fun h i => (endpoint_cap hd orth hp hr h i).2, fun h i => ?_⟩
  rw [(h i).2]
  norm_num

end
end Birrell.Decode.Classify

