module

public import Birrell.CycOrbit
public import Birrell.CycColumns

/-! The paper's original labels and the canonical coordinates of the crossing
certificates give the same triples, even with the plane and dimension fixed. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross.Cyc
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {P : M d d} {ν : Budget} {e q p l : ℝ}

/-- Unweighted unit columns, an arbitrary original labelling of the exclusion
effects, and the six-entry cyclic test with phases and optional conjugation.
There is no lower bound on the link, orientation or number of nonzero effects. -/
def originalAt (P : M d d) (ν : Budget) (e q p l : ℝ) : Prop :=
  ∃ (X : M d 4) (O : Fin 3 → M d d) (D : Fin 4 → M d d) (m : Fin 4),
    normalized X ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ (∀ i, (D i).PosSemidef) ∧ ∑ i, D i = 1 ∧
    D m = 0 ∧ identified (Xᴴ * X) m ∧
    (ν = .cap → ∀ i, 1-(P * pureLetters X i).trace.re ≤ e) ∧
    q = paperCost P (pureLetters X) ∧ p = success O (pureLetters X) ∧
    l = matchLoss (pureLetters X) D

/-- The data in Cross.seed, retaining the original projector as a parameter. -/
def fixedAt (P : M d d) (ν : Budget) (e q p l : ℝ) : Prop :=
  ∃ (W : M d 4) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    WeightedFour W ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ NullExclusion D ∧ D 3 = 0 ∧
    modal ((4:ℂ) • (Wᴴ*W)) ∧
    (ν = .cap → ∀ i, 1-(P*physical W i).trace.re ≤ e) ∧
    q = paperCost P (physical W) ∧ p = pureScore W O ∧ l = matchLoss (physical W) D

theorem to_fixed (h : originalAt P ν e q p l) : fixedAt P ν e q p l := by
  obtain ⟨X,O,D,m,hx,hp,hr,ho,hd,hs,hm,hi,hc,rfl,rfl,rfl⟩ := h
  obtain ⟨σ,u,he,hu,hg⟩ := (identification_iff (posSemidef_conjTranspose_mul_self X) hx).mp hi
  obtain ⟨F,hf,hb⟩ := reorder_success σ hu X ho
  obtain ⟨W,hw⟩ := as_unit (reorder σ u X)
  have hρ (i) : physical W i = pureLetters X (σ i) := by
    rw [← unit_states,← hw,reorder_state σ hu]
  refine ⟨W,F,D ∘ σ,?_,hp,hr,hf,reorder_exclusion σ ⟨hd,hs,m,hm⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [← unit_iff,← hw]
    exact reorder_unit σ hu hx
  · rw [Function.comp_apply,he,hm]
  · rwa [← unit_gram,← hw,reorder_gram]
  · intro a i
    rw [hρ]
    exact hc a (σ i)
  · rw [← unit_states,← hw,reorder_cost σ hu]
  · rw [← unit_score,← hw,hb]
  · rw [← unit_states,← hw,reorder_loss σ hu]

theorem from_fixed (h : fixedAt P ν e q p l) : originalAt P ν e q p l := by
  obtain ⟨W,O,D,hw,hp,hr,ho,hd,hm,hg,hc,rfl,rfl,rfl⟩ := h
  have hu := (unit_iff W).mpr hw
  refine ⟨unitForm W,O,D,3,hu,hp,hr,ho,hd.1,hd.2.1,hm,?_,?_,?_,?_,?_⟩
  · apply modal_identified (posSemidef_conjTranspose_mul_self _) hu
    rwa [unit_gram]
  · rwa [unit_states]
  · rw [unit_states]
  · rw [unit_score]
  · rw [unit_states]

theorem same_plane : originalAt P ν e q p l ↔ fixedAt P ν e q p l :=
  ⟨to_fixed,from_fixed⟩

def component (ν : Budget) (e q p l : ℝ) : Prop :=
  ∃ d : ℕ, ∃ P : M d d, originalAt P ν e q p l

theorem component_iff : component ν e q p l ↔ seed ν e q p l := by
  constructor
  · rintro ⟨d,P,h⟩
    obtain ⟨W,O,D,hw,hp,hr,ho,hd,hm,⟨B,V,U,hg,hb,hv,ha,hu⟩,hc,hq,hs,hl⟩ := to_fixed h
    exact ⟨d,W,P,O,D,B,V,U,hw,hp,hr,ho,hd,hm,hg,hb,hv,ha,hu,hc,hq,hs,hl⟩
  · rintro ⟨d,W,P,O,D,B,V,U,hw,hp,hr,ho,hd,hm,hg,hb,hv,ha,hu,hc,hq,hs,hl⟩
    exact ⟨d,P,from_fixed ⟨W,O,D,hw,hp,hr,ho,hd,hm,⟨B,V,U,hg,hb,hv,ha,hu⟩,hc,hq,hs,hl⟩⟩

end
end Birrell.Decode.Cross.Cyc
