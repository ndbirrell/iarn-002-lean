module

public import Birrell.CrossSearch
public import Birrell.CrossZero
public import Birrell.CrossProposition

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


open MeasureTheory Filter

/-- Exact smaller block eigenvalue at fixed modes. The spectral realization
attains a mean cost no larger than that of the supplied plane. -/
theorem mean_spectral {B V U q : ℝ}
    (bl : 0.33 ≤ B) (br : B ≤ 2.4) (v : 0 ≤ V) (u : 0 ≤ U) (sq : U^2 ≤ B)
    (vq : V ≤ 4*q) (hi : q ≤ critical) (hu : meanLink B (4*q-V) ≤ U) :
    let h := (B+1)/2 - Real.sqrt (((B-1)/2)^2+U^2)
    0 ≤ h ∧ h ≤ 4*q-V ∧ U=meanLink B h ∧
    ∃ c : Choice .mean ((V+h)/4), fullGram c.z.1 = gram3 (point B V U) ∧
      c.value (1/5) = value B V U ∧
      1-(J*letters4 c.z.1 3).trace.re = h*(B-h)/(B+1-2*h) := by
  intro h
  have r := critical_cutoffs.2
  have h0 : 0 ≤ h := sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by linarith,by linarith⟩)
  have hs : U^2 = (B-h)*(1-h) := by
    unfold h
    linarith only [Real.sq_sqrt
      (show 0 ≤ ((B-1)/2)^2+U^2 by positivity)]
  have hb : h ≤ B := by
    have l := Real.le_sqrt_of_sq_le (show ((1-B)/2)^2 ≤ ((B-1)/2)^2+U^2 by nlinarith)
    unfold h; linarith
  have qh : h ≤ 4*q-V := by
    by_contra! a
    have k := pow_le_pow_left₀ (by unfold meanLink;positivity) hu 2
    rw [meanLink,Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)),hs] at k
    linarith only [k,mul_pos (sub_pos.mpr a)
      (show 0 < B+1-h-(4*q-V) by linarith)]
  have link : U=meanLink B h := by rw [meanLink,← hs,Real.sqrt_sq u]
  have cost : 4*((V+h)/4)-V=h := by ring
  obtain ⟨c,g,t,w⟩ := prepare_mean (B:=B) (V:=V) (e:=(V+h)/4) (by linarith)
    (by linarith) v (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [cost,← link] at g t
  rw [cost] at w
  exact ⟨h0,qh,link,c,g,t,w⟩

private theorem zero_family {ν : Budget} {p l t : ℝ}
    (bound : ∀ q a b, seed ν 0 q a b → q ≤ 0 → a-b/5 ≤ t)
    (f : family ν 0 p l) : p-l/5 ≤ t := by
  obtain ⟨Ω,m,μ,hμ,c,a,b,ic,ia,ib,h,bd,rfl,rfl⟩ := f
  have cost : ∀ᵐ w ∂μ, c w ≤ 0 := by
    cases ν
    · have n : 0 ≤ᵐ[μ] c := by
        filter_upwards [h] with w hw
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := seed_coordinates hw
        exact q
      exact ((integral_eq_zero_iff_of_nonneg_ae n ic).mp
        (le_antisymm (bd rfl) (integral_nonneg_of_ae n))).le
    · filter_upwards [h] with w hw
      exact (seed_trial hw).cap
  have y : ∀ᵐ w ∂μ, a w - b w/5 ≤ t := by
    filter_upwards [h,cost] with w hw cw using bound _ _ _ hw cw
  have i := integral_mono_ae (ia.sub (ib.div_const 5)) (integrable_const t) y
  simpa only [Pi.sub_apply,Pi.div_apply,integral_sub ia (ib.div_const 5),
    integral_div,integral_const,probReal_univ,one_smul] using i

/-- The same optimizing mode and value apply to both zero-budget models,
even when shared randomness is allowed. -/
theorem zero_optimum :
    ∃ x ∈ Set.Icc (1.27615584:ℝ) 1.27615586,
      (∀ ν, cyclicOptimum ν 0 = zeroScore x) ∧
      ∀ y ∈ Set.Icc (0.33:ℝ) 2.4, y ≠ x → zeroScore y < zeroScore x := by
  obtain ⟨x,hx,m⟩ := zero_maximum
  refine ⟨x,hx,?_,m⟩
  intro ν
  have r : region ν 0 x 0 := ⟨by linarith [hx.1],by linarith [hx.2],le_rfl,
    by cases ν <;> norm_num [limit]⟩
  have upper : ∀ s ∈ cyclicScores ν 0, s ≤ zeroScore x := by
    rintro _ ⟨p,l,hf,rfl⟩
    refine zero_family ((two_variables ν le_rfl critical_range.1.le _).mpr ?_) hf
    intro B V h
    have z : V=0 := by
      have a := h.2.2.2
      cases ν <;> simp only [limit] at a <;> linarith [h.2.2.1]
    rw [z,zero_value ν h.1 h.2.1]
    exact (eq_or_ne B x).elim (by intro e;rw [e]) (fun n => (m B ⟨h.1,h.2.1⟩ n).le)
  obtain ⟨p,l,s,e⟩ := plane_seed le_rfl critical_range.1.le r
  rw [zero_value ν r.1 r.2.1] at e
  have z : zeroScore x ∈ cyclicScores ν 0 := ⟨p,l,single_family s le_rfl,e.symm⟩
  exact le_antisymm (csSup_le ⟨_,z⟩ upper) (le_csSup ⟨_,upper⟩ z)

end
end Birrell.Decode.Cross
