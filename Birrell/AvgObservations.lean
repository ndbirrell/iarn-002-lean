module

public import Birrell.AvgProtocol
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Coordinatewise statements of the budgets and the observed statistics. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {t : Leakage} {v : Bias} {l e : ℝ} {s : Set Outcome} {n : ℕ}

theorem avg_integral {b : Ω → Bias} (hb : Integrable b μ) :
    avg μ b = ∫ w, b w ∂μ := by
  funext j
  exact (eval_integral hb.eval j).symm

theorem integral_cost {a : Ω → Leakage} (ha : Integrable a μ) :
    Integrable (fun w => cost (a w)) μ ∧
    (∫ w, cost (a w) ∂μ) = cost (∫ w, a w ∂μ) := by
  have h i (_ : i ∈ Finset.univ) := ha.eval i
  refine ⟨(integrable_finsetSum _ h).div_const 4,?_⟩
  simp only [cost,integral_div,integral_finsetSum _ h,eval_integral ha.eval]

theorem integral_probability [IsProbabilityMeasure μ] {b : Ω → Bias} (hb : Integrable b μ) :
    Integrable (fun w => probability (b w)) μ ∧
    (∫ w, probability (b w) ∂μ) = probability (∫ w, b w ∂μ) := by
  have h i (_ : i ∈ Finset.univ) := hb.eval i
  have a := (integrable_finsetSum _ h).div_const 6
  refine ⟨(integrable_const _).add a,?_⟩
  simp only [probability,integral_add (integrable_const _) a,integral_const,probReal_univ,
    one_smul,integral_div,integral_finsetSum _ h,eval_integral hb.eval]

theorem integral_record {f : Ω → Outcome} (h : Integrable f μ) :
    (∫ w, f w ∂μ) = (∫ w,(f w).1 ∂μ, ∫ w,(f w).2.1 ∂μ, ∫ w,(f w).2.2 ∂μ) := by
  rw [← integral_pair h.snd.fst h.snd.snd,← integral_pair h.fst h.snd]

/-- Literal per-input expectations on an arbitrary probability space. -/
def inputBudget (n : ℕ) (e : ℝ) (v : Bias) (l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (a : Ω → Leakage) (b : Ω → Bias) (u : Ω → ℝ),
    (∀ i, Integrable (fun w => a w i) μ) ∧
    (∀ j, Integrable (fun w => b w j) μ) ∧ Integrable u μ ∧
    (∀ᵐ w ∂μ, (a w,b w,u w) ∈ plays n) ∧
    (∀ i, (∫ w, a w i ∂μ) ≤ e) ∧ v = avg μ b ∧ l = ∫ w,u w ∂μ

theorem input_iff : inputBudget n e v l ↔ averaged (plays n) e v l := by
  constructor
  · rintro ⟨Ω,m,μ,hμ,a,b,u,ha,hb,hu,hw,he,rfl,rfl⟩
    have ia : Integrable a μ := Integrable.of_eval ha
    have ib : Integrable b μ := Integrable.of_eval hb
    refine ⟨∫ w,a w ∂μ,⟨Ω,m,μ,hμ,fun w => (a w,b w,u w),ia.prodMk (ib.prodMk hu),hw,?_⟩,?_⟩
    · rw [integral_pair ia (ib.prodMk hu),integral_pair ib hu,avg_integral ib]
    · intro i
      rw [eval_integral ha]
      exact he i
  · rintro ⟨t,⟨Ω,m,μ,hμ,f,hi,hf,he⟩,ht⟩
    rw [integral_record hi] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,hv,hl⟩ := he
    refine ⟨Ω,m,μ,hμ,fun w => (f w).1,fun w => (f w).2.1,fun w => (f w).2.2,
      hi.fst.eval,hi.snd.fst.eval,hi.snd.snd,hf,?_,hv.trans (avg_integral hi.snd.fst).symm,hl⟩
    intro i
    rw [← eval_integral hi.fst.eval]
    exact ht i

/-- Mean cost is the only leakage statistic required in each seed. -/
def meanBudget (n : ℕ) (e : ℝ) (v : Bias) (l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c : Ω → ℝ) (b : Ω → Bias) (u : Ω → ℝ), Integrable c μ ∧
    (∀ j, Integrable (fun w => b w j) μ) ∧ Integrable u μ ∧
    (∀ᵐ w ∂μ, ∃ t, (t,b w,u w) ∈ plays n ∧ cost t = c w) ∧
    (∫ w, c w ∂μ) ≤ e ∧ v = avg μ b ∧ l = ∫ w,u w ∂μ

theorem meanBudget_of_mean (h : mean (plays n) e v l) : meanBudget n e v l := by
  obtain ⟨t,⟨Ω,m,μ,hμ,f,hi,hf,he⟩,ht⟩ := h
  rw [integral_record hi] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨ic,hc⟩ := integral_cost hi.fst
  refine ⟨Ω,m,μ,hμ,fun w => cost (f w).1,fun w => (f w).2.1,fun w => (f w).2.2,
    ic,hi.snd.fst.eval,hi.snd.snd,hf.mono (fun w hw => ⟨(f w).1,hw,rfl⟩),?_,
    he.2.1.trans (avg_integral hi.snd.fst).symm,he.2.2⟩
  rwa [hc,← he.1]

end
end Birrell.Decode.PerInput
