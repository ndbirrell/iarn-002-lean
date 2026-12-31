module

public import Birrell.StabRoot
public import Birrell.ExFrames

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

/-- The six unordered pairs, represented by increasing indices. -/
def pairs4 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2

theorem pairs4_nonempty : pairs4.Nonempty := ⟨(0,1),by decide⟩

/-- G is the Gram matrix of the half-scaled columns. With k=1 this is
N_e of Theorem 2. With k=2 it measures squared overlaps instead. -/
def stabilityError (k : ℕ) (e : ℝ) (G : M 4 4) (a b : ℝ) :=
  a^2+b^2 + pairs4.sup' pairs4_nonempty (fun p =>
    (Real.sqrt (16*Complex.normSq (G p.1 p.2))^k - targetH e^k)^2)

theorem stabilityError_lower {i l : Fin 4} (h : i < l)
    (k : ℕ) (e : ℝ) (G : M 4 4) (a b : ℝ) :
    a^2+b^2+(Real.sqrt (16*Complex.normSq (G i l))^k-targetH e^k)^2 ≤
      stabilityError k e G a b := by
  apply add_le_add le_rfl
  exact Finset.le_sup' (s:=pairs4) (fun p =>
    (Real.sqrt (16*Complex.normSq (G p.1 p.2))^k - targetH e^k)^2)
      (show (i,l) ∈ pairs4 from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem stabilityError_upper {k : ℕ} {e a b r : ℝ} {G : M 4 4}
    (h : ∀ i l : Fin 4, i < l →
      a^2+b^2+(Real.sqrt (16*Complex.normSq (G i l))^k-targetH e^k)^2 ≤ r) :
    stabilityError k e G a b ≤ r := by
  rw [stabilityError,add_comm,← le_sub_iff_add_le]
  apply Finset.sup'_le
  intro p hp
  rw [le_sub_iff_add_le,add_comm]
  exact h p.1 p.2 (Finset.mem_filter.mp hp).2

theorem stabilityError_nonneg (k : ℕ) (e : ℝ) (G : M 4 4) (a b : ℝ) :
    0 ≤ stabilityError k e G a b :=
  le_trans (by positivity) (stabilityError_lower (show (0:Fin 4)<1 by decide) k e G a b)

/-- Spectral data and the measured error for one draw. All orderings
with ties are allowed. No cost constraint is imposed on a draw. -/
def tupleError {d : ℕ} (k : ℕ) (e : ℝ) (A : M d 4) (r : ℝ) : Prop :=
  ∃ (q a b : ℝ) (V : unitary (M 4 4)), Ordered q a b ∧
    Aᴴ*A = spectralMat V (spec q a b) ∧ r=stabilityError k e (Aᴴ*A) a b

theorem tupleError_exists {d : ℕ} {A : M d 4} (k : ℕ) (e : ℝ) (h : WeightedFour A) :
    ∃ r, tupleError k e A r := by
  obtain ⟨q,a,b,V,u,t⟩ := gram_spectrum h
  exact ⟨_,q,a,b,V,u,t,rfl⟩

theorem tupleError.nonneg {d k : ℕ} {A : M d 4} {e r : ℝ} (h : tupleError k e A r) :
    0 ≤ r := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact stabilityError_nonneg _ _ _ _ _

def meanBias (v : Fin 3 → ℝ) := (∑ j, v j)/3
def stabilityDeficit (e : ℝ) (v : Fin 3 → ℝ) := 6*C e*(C e-meanBias v)

theorem margin_deficit {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) (v : Fin 3 → ℝ) :
    margin e (fun _ => C e) v e = stabilityDeficit e v := by
  simp only [margin,stabilityDeficit,meanBias,Fin.sum_univ_three]
  linear_combination -3*C_sq lo hi

end
end Birrell.Decode
