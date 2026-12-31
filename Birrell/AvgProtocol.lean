module

public import Birrell.AvgAction

/-! The allowed exclusion labels may depend on the seed. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d n : ℕ} {e l : ℝ} {v : Bias}

theorem outputs_relabel {D : Fin 4 → M d d} (h : outputs n D)
    (σ : Equiv.Perm (Fin 4)) : outputs n (D ∘ σ) := by
  obtain ⟨hd,hs,s,hc,hz⟩ := h
  refine ⟨fun i => hd _,(Equiv.sum_comp σ D).trans hs,s.map σ.symm.toEmbedding,
    by rwa [Finset.card_map],fun i hi => hz (σ i) ?_⟩
  intro a
  exact hi (Finset.mem_map.mpr ⟨σ i,a,σ.symm_apply_apply i⟩)

/-- Single-seed data for the protocol with up to n exclusion labels. -/
def plays (n : ℕ) : Set Outcome :=
  {z | ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ outputs n D ∧
    z = (leaks P ρ,response (withPrior ρ) O,matchLoss ρ D)}

theorem plays_stable (n : ℕ) : stable (plays n) := by
  rintro _ ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,rfl⟩ g
  refine ⟨d,ρ ∘ shift g,P,answers O g,D ∘ shift g,fun i => hρ _,hp,hr,
    answers_valid ho g,outputs_relabel hd _,?_⟩
  have loss : matchLoss (ρ ∘ shift g) (D ∘ shift g) = matchLoss ρ D :=
    Equiv.sum_comp (shift g) (fun i => (D i * ρ i).trace.re)
  rw [responses_fixed,loss]
  rfl

/-- Equality of the (b,L) regions, for every bound on the number of outputs. -/
theorem protocol (n : ℕ) (e : ℝ) :
    {z : Bias × ℝ | averaged (plays n) e z.1 z.2} =
    {z : Bias × ℝ | mean (plays n) e z.1 z.2} := by
  ext z
  exact averaged_iff (plays_stable n)

/-- The whole region is realised with equal expected leakage on all four inputs. -/
theorem uniform_region (n : ℕ) :
    mean (plays n) e v l ↔ ∃ c ≤ e, law (plays n) (fun _ => c,v,l) := by
  refine ⟨equal_leakage (plays_stable n),?_⟩
  rintro ⟨c,hc,h⟩
  exact averaged_to_mean ⟨_,h,fun _ => hc⟩

/-- Correspondence to the two output restrictions in Decode.strategy. -/
def limit : Count → ℕ
  | .three => 3
  | .four => 4

theorem outputs_iff (k : Count) (D : Fin 4 → M d d) :
    outputs (limit k) D ↔ valid k D := by
  constructor
  · rintro ⟨hd,hs,s,hc,hz⟩
    refine ⟨hd,hs,fun hk => ?_⟩
    subst k
    have hn : s ≠ Finset.univ := by
      intro he
      rw [he] at hc
      norm_num [limit] at hc
    by_contra! h
    apply hn
    exact Finset.eq_univ_of_forall fun i => by
      by_contra hi
      exact h i (hz i hi)
  · rintro ⟨hd,hs,hzero⟩
    refine ⟨hd,hs,?_⟩
    cases k with
    | three =>
      obtain ⟨m,hm⟩ := hzero rfl
      refine ⟨Finset.univ.erase m,by simp [limit],?_⟩
      intro i a
      have hi : i=m := by simpa using a
      rwa [hi]
    | four => exact ⟨Finset.univ,by simp [limit],by simp⟩

theorem plays_iff {z : Outcome} (n : ℕ) :
    z ∈ plays n ↔ ∃ d, z ∈ records d n := Iff.rfl

end
end Birrell.Decode.PerInput
