module

public import Birrell.PairOptimum
public import Birrell.AvgResults

/-! Connect loss at the binary ceiling to the full-bias model with a
natural-number output limit and the third leakage convention. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open PerInput

variable {n : ℕ} {c e p l : ℝ} {v : Bias}

theorem mean_run_iff :
    run .mean n e c p l ↔
      ∃ v, (∃ t, (t,v,l) ∈ plays n ∧ PerInput.cost t = c) ∧ p = probability v := by
  simp only [seed_mean]
  constructor
  · rintro ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,_,rfl,rfl,rfl⟩
    exact ⟨_,⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨_,⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,by simp,rfl,rfl,rfl⟩

theorem of_input (h : inputBudget n e v l) : scheme .mean n e (probability v) l := by
  obtain ⟨Ω,m,μ,hμ,c,b,u,ic,ib,iu,hw,hc,rfl,rfl⟩ := equivalence.mp h
  have hb : Integrable b μ := Integrable.of_eval ib
  obtain ⟨ip,hp⟩ := integral_probability hb
  exact ⟨Ω,m,μ,hμ,c,fun w => probability (b w),u,ic,ip,iu,
    hw.mono (fun w ht => mean_run_iff.mpr ⟨b w,ht,rfl⟩),fun _ => hc,
    by rw [avg_integral hb,hp],rfl⟩

/-- Only the observable statistics are integrated. A measurable selection
of unreported biases or individual costs is unnecessary. -/
theorem mean_scheme_iff :
    scheme .mean n e p l ↔ ∃ v, inputBudget n e v l ∧ p = probability v := by
  constructor
  · rintro ⟨Ω,m,μ,hμ,c,u,w,ic,iu,iw,ht,hc,rfl,rfl⟩
    have hm : ∀ᵐ x ∂μ, (c x,u x,w x) ∈ report '' hull n := by
      filter_upwards [ht] with x hx
      obtain ⟨b,⟨t,hp,he⟩,hb⟩ := mean_run_iff.mp hx
      exact ⟨(t,b,w x),play_mem hp,Prod.ext he (Prod.ext hb.symm rfl)⟩
    have hv := (convex_reports _).integral_mem (compact_reports _).isClosed hm
      (ic.prodMk (iu.prodMk iw))
    rw [integral_pair ic (iu.prodMk iw),integral_pair iu iw] at hv
    obtain ⟨⟨t,b,z⟩,hz,he⟩ := hv
    simp only [report,Prod.mk.injEq] at he
    refine ⟨b,equivalence.mpr (meanBudget_of_mean ⟨t,?_,he.1.trans_le (hc rfl)⟩),
      he.2.1.symm⟩
    rw [← he.2.2]
    exact law_iff.mpr hz
  · rintro ⟨v,hv,rfl⟩
    exact of_input hv

def inputLosses (n : ℕ) (e : ℝ) : Set ℝ :=
  {l | ∃ v, inputBudget n e v l ∧ (∑ j,v j)/3 = C e}

theorem probability_ceiling (e : ℝ) (v : Bias) :
    R e = probability v ↔ (∑ j,v j)/3 = C e := by
  rw [probability_eq,R]
  constructor <;> intro h <;> linarith

theorem input_losses_eq (n : ℕ) (e : ℝ) :
    inputLosses n e = atCeiling .mean n e := by
  ext l
  simp only [inputLosses,atCeiling,Set.mem_ofPred_eq,mean_scheme_iff,probability_ceiling]

theorem input_minima (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsLeast (inputLosses 1 e) (L1 e) ∧ IsLeast (inputLosses 2 e) (L2 e) := by
  rw [input_losses_eq,input_losses_eq]
  exact ⟨one_minimum _ lo hi,two_minimum _ lo hi⟩

end
end Birrell.Decode.Few
