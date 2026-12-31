module

public import Birrell.AvgUniform
public import Birrell.AvgSigns

/-! On observable records the sign-pair action permutes only the leakage
coordinates. The probability space may be arbitrary. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def relabel (g : Fin 4) : Outcome →L[ℝ] Outcome :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1 ∘ shift g,z.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def equalize (z : Outcome) : Outcome := (fun _ => cost z.1,z.2)

theorem uniform_action (z : Outcome) :
    (1/4:ℝ) • ∑ g, relabel g z = equalize z := by
  apply Prod.ext
  · funext i
    change (1/4:ℝ) * (∑ g, relabel g z).1 i = cost z.1
    rw [Prod.fst_sum,Finset.sum_apply]
    change (1/4:ℝ) * ∑ g, z.1 (shift g i) = cost z.1
    rw [shift_sum,cost]
    ring
  · change (1/4:ℝ) • (∑ g, relabel g z).2 = z.2
    rw [Prod.snd_sum]
    change (1/4:ℝ) • ∑ _g : Fin 4, z.2 = z.2
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    norm_num

/-- A probability law on admissible single-seed records. There is no
measurability requirement on the choice of matrices realising those records. -/
def law (s : Set Outcome) (z : Outcome) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (f : Ω → Outcome), Integrable f μ ∧ (∀ᵐ w ∂μ, f w ∈ s) ∧ z = ∫ w, f w ∂μ

def stable (s : Set Outcome) : Prop := ∀ z ∈ s, ∀ g, relabel g z ∈ s

variable {s : Set Outcome} {z : Outcome} {e : ℝ} {v : Bias} {l : ℝ}

/-- Share the original seed and one additional uniform sign pair. Each
conditional bias and the exclusion loss are preserved at every draw. -/
theorem law.equalized (h : law s z) (hs : stable s) : law s (equalize z) := by
  obtain ⟨Ω,m,μ,hμ,f,hi,hf,rfl⟩ := h
  let F (x : Fin 4 × Ω) := relabel x.1 (f x.2)
  obtain ⟨ii,avg⟩ := uniform_integral (μ:=μ) (f:=F)
    (fun g => (relabel g).integrable_comp hi)
  refine ⟨_,_,_,uniform_prob μ,F,ii,uniform_ae (fun g => hf.mono fun w hw => hs _ hw g),?_⟩
  rw [avg,← uniform_action]
  congr 1
  exact Finset.sum_congr rfl fun g _ => ((relabel g).integral_comp_comm hi).symm

/-- In this representation all four leakage populations are observable.
The mean rule places a single bound on their average. -/
def mean (s : Set Outcome) (e : ℝ) (v : Bias) (l : ℝ) : Prop :=
  ∃ t, law s (t,v,l) ∧ cost t ≤ e

/-- Each leakage is bounded after expectation over the shared seed. -/
def averaged (s : Set Outcome) (e : ℝ) (v : Bias) (l : ℝ) : Prop :=
  ∃ t, law s (t,v,l) ∧ ∀ i, t i ≤ e

theorem cost_le {t : Leakage} (h : ∀ i, t i ≤ e) : cost t ≤ e := by
  rw [cost,Fin.sum_univ_four]
  linarith [h 0,h 1,h 2,h 3]

theorem averaged_to_mean (h : averaged s e v l) : mean s e v l := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht,cost_le he⟩

theorem equal_leakage (hs : stable s) (h : mean s e v l) :
    ∃ c ≤ e, law s (fun _ => c,v,l) := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨cost t,he,ht.equalized hs⟩

theorem averaged_iff (hs : stable s) : averaged s e v l ↔ mean s e v l := by
  refine ⟨averaged_to_mean,fun h => ?_⟩
  obtain ⟨c,hc,hl⟩ := equal_leakage hs h
  exact ⟨_,hl,fun _ => hc⟩

end
end Birrell.Decode.PerInput
