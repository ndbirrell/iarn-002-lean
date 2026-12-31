module

public import Birrell.CrossCertificate
public import Birrell.CrossDomain

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


def cyclicScores (ν : Budget) (e : ℝ) : Set ℝ :=
  {s | ∃ p l, family ν e p l ∧ s=p-l/5}

def cyclicOptimum (ν : Budget) (e : ℝ) := sSup (cyclicScores ν e)

variable {ν : Budget} {e t : ℝ}

theorem cyclic_le (ht : 0 ≤ t) (h : ∀ p l, family ν e p l → p-l/5 ≤ t) :
    cyclicOptimum ν e ≤ t := by
  by_cases hn : (cyclicScores ν e).Nonempty
  · refine csSup_le hn ?_
    rintro _ ⟨p,l,g,rfl⟩
    exact h p l g
  · rw [cyclicOptimum,Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]
    exact ht

/-- The component estimate remains valid after integration, with arbitrary
seed-dependent dimensions and planes. -/
theorem lower_endpoints :
    (∀ e : ℝ, e ≤ 0.0027489 → cyclicOptimum .mean e ≤ 0.78867508) ∧
    (∀ e : ℝ, e ≤ 0.0027809 → cyclicOptimum .cap e ≤ 0.78867508) := by
  constructor
  · intro e he
    exact cyclic_le (by norm_num) fun _ _ => family_bound_at
      (by norm_num : (0:ℝ) ≤ 1.413396) (by simp) he
      (fun _ _ _ h => mean_component mean_rectangle h)
  · intro e he
    apply cyclic_le (by norm_num)
    intro p l g
    exact family_bound_at (by norm_num : (0:ℝ) ≤ 0) (by simp) he
      (fun _ _ _ h => by simpa only [zero_mul,add_zero] using cap_component cap_rectangle he h) g

theorem improving_sup (h : improving ν e) (hi : e ≤ 1/2) :
    R 0 < cyclicOptimum ν e := by
  obtain ⟨lo,p,l,g,f⟩ := h
  apply f.trans_le
  apply le_csSup _ (show p-l/5 ∈ cyclicScores ν e from ⟨p,l,g,rfl⟩)
  refine ⟨R e,?_⟩
  rintro _ ⟨p,l,h,rfl⟩
  have hs := family_strategy h
  linarith only [hs.ceiling lo hi, hs.nonneg]

theorem upper_endpoints : R 0 < cyclicOptimum .mean 0.0027490 ∧
    R 0 < cyclicOptimum .cap 0.0027810 :=
  ⟨improving_sup improving_endpoints.1 (by norm_num),
    improving_sup improving_endpoints.2 (by norm_num)⟩

/-- Strict threshold crossing has the same infimum in the existence
and supremum formulations, without assuming an optimizer exists. -/
theorem crossing_inf (ν : Budget) :
    cyclicCrossing ν = sInf {e | 0 ≤ e ∧ R 0 < cyclicOptimum ν e} := by
  let S := {e | 0 ≤ e ∧ R 0 < cyclicOptimum ν e}
  have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hx : ∃ x ∈ S, x ≤ 1/2 := by
    cases ν
    · exact ⟨0.0027490,⟨by norm_num,upper_endpoints.1⟩,by norm_num⟩
    · exact ⟨0.0027810,⟨by norm_num,upper_endpoints.2⟩,by norm_num⟩
  obtain ⟨x,hx,hi⟩ := hx
  change cyclicCrossing ν = sInf S
  apply le_antisymm
  · apply le_csInf (show S.Nonempty from ⟨x,hx⟩)
    rintro e ⟨he,t⟩
    apply csInf_le (show BddBelow {e | improving ν e} from ⟨0,fun _ h => h.1⟩)
    change improving ν e
    refine ⟨he,?_⟩
    by_contra! hh
    exact t.not_ge (cyclic_le (by linarith [target_decimal.1]) hh)
  · apply le_csInf (crossing_nonempty ν)
    intro e he
    rcases le_total e (1/2) with a|a
    · exact csInf_le hb (show e ∈ S from ⟨he.1,improving_sup he a⟩)
    · exact (csInf_le hb hx).trans (hi.trans a)

/-- Paper 1, Proposition 1. Only the two upper bounds are asserted
for the unrestricted optimized scores. -/
theorem proposition1 :
    (0.0027489 ≤ cyclicCrossing .mean ∧ cyclicCrossing .mean ≤ 0.0027490) ∧
    (0.0027809 ≤ cyclicCrossing .cap ∧ cyclicCrossing .cap ≤ 0.0027810) ∧
    allCrossing .mean ≤ 0.0027490 ∧ allCrossing .cap ≤ 0.0027810 := by
  obtain ⟨m,c⟩ := crossings mean_rectangle cap_rectangle
  exact ⟨m,c,(all_le_cyclic .mean).trans m.2,(all_le_cyclic .cap).trans c.2⟩

end
end Birrell.Decode.Cross
