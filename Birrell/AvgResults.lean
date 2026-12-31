module

public import Birrell.AvgScores
public import Birrell.AttMaximum
public import Birrell.CubicStatement

/-! Paper 1, Eq. (mean) and the convention averaging leakage separately
on each input. The seedwise cap remains a different constraint. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {e p l γ : ℝ} {v : Bias} {k : Count}

theorem probability_eq (v : Bias) :
    probability v = (1 + (∑ j, v j)/3)/2 := by unfold probability;ring

/-- Either convention is equivalent to a shared strategy giving every input
the same expected leakage. All three signed biases and the total loss are fixed. -/
theorem input_uniform :
    inputBudget n e v l ↔ ∃ c ≤ e, law (plays n) (fun _ => c,v,l) :=
  equivalence.trans mean_iff_uniform

def inputScores (n : ℕ) (e γ : ℝ) : Set ℝ :=
  {s | ∃ v l, inputBudget n e v l ∧ s = probability v - γ*l}

def inputOptimum (n : ℕ) (e γ : ℝ) := sSup (inputScores n e γ)

theorem all_penalties (n : ℕ) (e γ : ℝ) :
    inputScores n e γ = {s | ∃ v l, meanBudget n e v l ∧ s = probability v - γ*l} := by
  simp only [inputScores,equivalence]

theorem score_set (k : Count) (e γ : ℝ) :
    inputScores (limit k) e γ = attainable .mean k e γ := by
  ext s
  constructor
  · rintro ⟨b,l,h,rfl⟩
    exact ⟨_,l,strategy_iff.mpr ⟨b,h,rfl⟩,rfl⟩
  · rintro ⟨p,l,h,rfl⟩
    obtain ⟨b,hb,rfl⟩ := strategy_iff.mp h
    exact ⟨b,l,hb,rfl⟩

theorem optimum_eq (k : Count) (e γ : ℝ) :
    inputOptimum (limit k) e γ = optimum .mean k e γ := by
  rw [inputOptimum,score_set,optimum]

theorem attainment (k : Count) (lo : 0 ≤ e) (γ : ℝ) :
    IsGreatest (inputScores (limit k) e γ) (optimum .mean k e γ) := by
  rw [score_set]
  exact Att.attainment _ _ lo _

theorem from_cap (h : strategy .cap k e p l) :
    ∃ v, inputBudget (limit k) e v l ∧ p = probability v := by
  apply strategy_iff.mp
  obtain ⟨Ω,m,μ,hμ,c,b,u,ic,ib,iu,hw,_,rfl,rfl⟩ := h
  refine ⟨Ω,m,μ,hμ,c,b,u,ic,ib,iu,?_,fun _ => ?_,rfl,rfl⟩
  · filter_upwards [hw] with x hx
    obtain ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,_,hc,hb,hl⟩ := hx
    exact ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,by simp,hc,hb,hl⟩
  · simpa using integral_mono_ae ic (integrable_const e) (hw.mono fun _ h => h.cap)

/-- Each of the four expectations can be bounded although a seedwise cap
of the same size would strictly reduce the optimal three-output score. -/
theorem strict_near_contact (hg : 0 < γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      optimum .cap .three (critical-δ) γ < inputOptimum 3 (critical-δ) γ := by
  obtain ⟨r,hr,h⟩ := separate_caps_strict hg
  refine ⟨r,hr,fun δ hδ hu => ?_⟩
  rw [show (3:ℕ) = limit .three from rfl,optimum_eq]
  exact h δ hδ hu

end
end Birrell.Decode.PerInput
