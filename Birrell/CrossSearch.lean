module

public import Birrell.CrossPlane

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {e q p l B V U : ℝ} {ν : Budget}

theorem mean_decrease (hB : 0.33 ≤ B) (v : 0 ≤ V)
    (hi : e ≤ critical) (lq : q ≤ e) :
    meanLink B (4*e-V) ≤ meanLink B (4*q-V) := by
  have r := critical_cutoffs.2
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- Each retained coordinate pair gives an attainable score at exact
allowance. Every single feasible seed is bounded by such a pair. -/
theorem component_reduction (lo : 0 ≤ e) (hi : e ≤ critical) (hc : q ≤ e)
    (hs : seed ν e q p l) :
    ∃ B V, region ν e B V ∧ p-l/5 ≤ planeValue ν e B V := by
  obtain ⟨B,V,U,W,g,hB,hV,hVA,hU,sq,w,z,_,_,pair,weights⟩ := seed_coordinates hs
  have q4 : 4*q ≤ 268/1000 := by linarith [critical_cutoffs.2]
  obtain ⟨v,mean⟩ := reduce_mean hB hV hVA hU sq q4 pair
  by_cases big : 2.4 ≤ max (3-B-V) B
  · refine ⟨1,2*e,reference_region ν lo,?_⟩
    rw [reference_value ν lo hi]
    have raw := ((seed_trial hs).single hc).ceiling lo (hi.trans critical_range.2.le)
    have a := large_penalty (hV.trans hVA) hB hV (by ring) big
    have y : Real.sqrt (2*(1-e)) ≤ 1.415 := by
      rw [Real.sqrt_le_iff];constructor <;> linarith
    have m : max (Real.sqrt (2*(1-e))-1-Real.sqrt (2*e)) 0 ≤ 0.415 :=
      max_le (by linarith [Real.sqrt_nonneg (2*e)]) (by norm_num)
    have b := pow_le_pow_left₀ (le_max_right _ _) m 2
    unfold L3
    linarith only [b,z,raw,a.1,a.2]
  obtain ⟨aa,bb⟩ := max_lt_iff.mp (lt_of_not_ge big)
  have bl : 0.33 ≤ B := by linarith
  have br : B ≤ 2.4 := bb.le
  have aux : region ν e B V ∧ link ν e B V ≤ U := by
    cases ν
    · exact ⟨⟨bl,br,hV,show V ≤ 4*e by linarith⟩,
        (mean_decrease bl hV hi hc).trans (mean (by linarith) (by linarith))⟩
    · obtain ⟨s,r⟩ := reduce_cap (by linarith : 33/100 ≤ B) (by linarith)
        hV hVA hU sq lo (by linarith [critical_cutoffs.2]) (weights rfl _ le_rfl)
      exact ⟨⟨bl,br,hV,s⟩,r⟩
  refine ⟨B,V,aux.1,?_⟩
  exact (show p-l/5 ≤ value B V U from sub_le_sub w
    (div_le_div_of_nonneg_right z (by norm_num))).trans
    (value_mono g (link_positive lo hi aux.1).le aux.2)

/-- Exact elimination of all other preparation, plane and readout
variables from any upper-bound question for one component. In the
mean model a mixture may have components of different costs. -/
theorem two_variables (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ critical) (t : ℝ) :
    (∀ q p l, seed ν e q p l → q ≤ e → p-l/5 ≤ t) ↔
    (∀ B V, region ν e B V → planeValue ν e B V ≤ t) := by
  constructor
  · intro h B V s
    obtain ⟨p,l,z,a⟩ := plane_seed lo hi s
    exact a ▸ h _ _ _ z le_rfl
  · intro h q p l z hc
    obtain ⟨B,V,s,w⟩ := component_reduction lo hi hc z
    exact w.trans (h B V s)

end
end Birrell.Decode.Cross
