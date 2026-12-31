module

public import Birrell.PairEffects
public import Birrell.StabRoot

/-! Paper 1, one and two exclusion labels. Conditional error probabilities
are summed over labels, without the input prior. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def L1 (_e : ℝ) : ℝ := 1
def L2 (e : ℝ) : ℝ := 1 - Real.sqrt (1-(targetH e)^2)

namespace Few
open PerInput (outputs)
variable {d : ℕ} {ρ D : Fin 4 → M d d} {e : ℝ}

def losses (n : ℕ) (ρ : Fin 4 → M d d) :=
  {l : ℝ | ∃ D, outputs n D ∧ l = matchLoss ρ D}

theorem singleton_effect (h : outputs 1 D) :
    ∃ i, D i = 1 ∧ ∀ a, a ≠ i → D a = 0 := by
  obtain ⟨_,hs,s,hc,hz⟩ := h
  obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
  have z : ∀ a, a ≠ i → D a = 0 := by
    intro a ne
    exact hz a fun ha => ne (Finset.mem_singleton.mp (hi ha))
  refine ⟨i,?_,z⟩
  rw [Finset.sum_eq_single i (fun a _ ha => z a ha) (by simp)] at hs
  exact hs

theorem one_loss (hρ : ∀ i, Density (ρ i)) (h : outputs 1 D) :
    matchLoss ρ D = 1 := by
  obtain ⟨i,hi,hz⟩ := singleton_effect h
  rw [matchLoss,Finset.sum_eq_single i,hi,Matrix.one_mul,(hρ i).2,Complex.one_re]
  · intro a _ ha
    simp [hz a ha]
  · simp

theorem one_exists (d : ℕ) (i : Fin 4) :
    outputs 1 (fun a => if a=i then (1:M d d) else 0) := by
  refine ⟨fun a => ?_,by simp,{i},by simp,?_⟩
  · dsimp only
    split
    · exact PosSemidef.one
    · exact PosSemidef.zero
  · simp

theorem one_set (hρ : ∀ i, Density (ρ i)) : losses 1 ρ = {1} := by
  ext l
  constructor
  · rintro ⟨D,hd,rfl⟩
    exact one_loss hρ hd
  · intro hl
    exact ⟨_,one_exists d 0,(show l = 1 from hl).trans (one_loss hρ (one_exists d 0)).symm⟩

/-- Pad any smaller support by a zero effect. -/
theorem two_iff : outputs 2 D ↔ ∃ i j, i ≠ j ∧ Selected i j D := by
  constructor
  · rintro ⟨hd,hs,s,hc,hz⟩
    obtain ⟨t,ht,_,hc'⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
      hc (by simp)
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc'
    exact ⟨i,j,hij,hd,hs,fun a ai aj => hz a fun ha => by
      have h := ht ha
      simp [ai,aj] at h⟩
  · rintro ⟨_,_,_,h⟩
    exact selected_outputs h

theorem two_least (hρ : ∀ i, Density (ρ i)) {u : ℝ}
    (h : ∀ i j, i ≠ j → 1 - traceNorm (ρ i - ρ j)/2 = u) :
    IsLeast (losses 2 ρ) u := by
  constructor
  · obtain ⟨D,hd,he⟩ := (pair_min hρ (show (0:Fin 4) ≠ 1 by decide)).1
    exact ⟨D,selected_outputs hd,(h 0 1 (by decide)).symm.trans he⟩
  · rintro l ⟨D,hd,rfl⟩
    obtain ⟨i,j,hij,hs⟩ := two_iff.mp hd
    rw [← h i j hij]
    exact (pair_min hρ hij).2 ⟨D,hs,rfl⟩

theorem L2_zero : L2 (1/2) = 0 := by norm_num [L2,targetH]

theorem L2_range (lo : 0 ≤ e) (hi : e ≤ 1/2) : 0 ≤ L2 e ∧ L2 e < 1 := by
  have a : (1-2*e)^2/3 < 1 := by nlinarith
  have p := Real.sq_sqrt (show 0 ≤ 1-(1-2*e)^2/3 by linarith)
  have q := Real.sqrt_pos.mpr (show 0 < 1-(1-2*e)^2/3 by linarith)
  rw [L2,targetH_sq]
  constructor <;> nlinarith [sq_nonneg (1-2*e)]

theorem L2_pos (lo : 0 ≤ e) (hi : e < 1/2) : 0 < L2 e := by
  have t : 0 < (1-2*e)^2/3 := by
    have : 0 < 1-2*e := by linarith
    positivity
  have s := Real.sq_sqrt (show 0 ≤ 1-(1-2*e)^2/3 by nlinarith)
  rw [L2,targetH_sq]
  nlinarith

end Few
end
end Birrell.Decode
