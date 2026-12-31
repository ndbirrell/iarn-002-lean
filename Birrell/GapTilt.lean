module

public import Birrell.ExUniform

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Tilt hiding R

/-- Both signs of the tilt are admissible throughout the wider interval.
The square roots in the two varying entries remain real there. -/
theorem wide_params {e t : ℝ} (lo : 0 ≤ e) (lt : e < critical)
    (ht : -(1/2) ≤ t) (hu : t ≤ 1/2) :
    Tilt.Params v3 s3 (Real.sqrt (1-e)) (Real.sqrt (2*(1-e)-t)) (Real.sqrt (1-e+t))
      (Real.sqrt e) (Real.sqrt (2*e)) e t := by
  have hi := lt.trans critical_range.2
  refine ⟨wave,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact Complex.conj_ofReal _ | (rw [← Complex.ofReal_pow,Real.sq_sqrt (by linarith)])
  all_goals push_cast
  all_goals rfl

/-- The supplied plane has leakage exactly e for every input. A single
trial with any valid three-label measurement works under either budget. -/
theorem wide_tilt_trial (ν : Budget) {e t : ℝ} (lo : 0 ≤ e) (lt : e < critical)
    (ht : -(1/2) ≤ t) (hu : t ≤ 1/2) {O : Fin 3 → M 4 4} (ho : ∀ j, BinaryObservable (O j))
    {D : Fin 4 → M 4 4} (hD : NullExclusion D) :
    strategy ν .three e (success O (letters4 (family e t))) (matchLoss (letters4 (family e t)) D) := by
  have h := wide_params lo lt ht hu
  apply trial.single (c:=e) _ le_rfl
  refine ⟨4,letters4 (family e t),P,O,D,fun i => (letters4_pure h.gram i).1,plane.1,plane.2,ho,
    ⟨hD.1,hD.2.1,fun _ => hD.2.2⟩,fun _ i => ?_,(full_cost h.cost).symm,rfl,rfl⟩
  have s : (P*letters4 (family e t) i).trace.re=1-e := h.cost i
  rw [s]; linarith

/-- Only the binary ceiling is needed for the reflected tilt, so its
exclusion measurement can be chosen independently of the tilt. -/
theorem negative_trial {e t : ℝ} (lo : 0 ≤ e) (lt : e < critical)
    (ht : 0 ≤ t) (hu : t ≤ 1/2) {O : Fin 3 → M 4 4} (ho : ∀ j, BinaryObservable (O j)) :
    success O (letters4 (Tilt.family e (-t))) ≤ R e := by
  have hi := (lt.trans critical_range.2).le
  obtain ⟨_,hD,_⟩ := Tilt.exclusion (t:=0) lo hi (by norm_num) (by norm_num)
  exact (wide_tilt_trial .cap (t:=-t) lo lt (by linarith) (by linarith) ho hD).ceiling lo hi

/-- At the first endpoint the residual is positive, and at 1/2 it is
nonpositive. Rationalizing both varying roots controls the displacement
of any zero in the interval. -/
theorem tilt_root {e : ℝ} (lo : 0 ≤ e) (lt : e < critical) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ t ≤ 18*(critical-e) ∧
      Real.sqrt (2*(1-e)-t) - Real.sqrt (1+t) - Real.sqrt (2*e) = 0 := by
  have hi := lt.trans critical_range.2
  let f := fun t : ℝ => Real.sqrt (2*(1-e)-t) - Real.sqrt (1+t) - Real.sqrt (2*e)
  have h0 : 0 ≤ f 0 := by
    simpa [f] using ((below_threshold lo hi.le).mpr lt).le
  have h1 : f (1/2) ≤ 0 := by
    unfold f
    linarith [Real.sqrt_nonneg (2*e),
      Real.sqrt_le_sqrt (show 2*(1-e)-1/2 ≤ 1+1/2 by linarith)]
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,⟨ht,hu⟩,root⟩ :=
    intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num) cf.continuousOn ⟨h1,h0⟩
  refine ⟨t,ht,hu,?_,root⟩
  have left : Real.sqrt (2*(1-e)) - Real.sqrt (2*(1-e)-t) ≥ t/3 := by
    have cmp := Real.sqrt_le_sqrt (show 2*(1-e)-t ≤ 2*(1-e) by linarith)
    have ub : Real.sqrt (2*(1-e)) ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    nlinarith only [Real.sq_sqrt (show 0 ≤ 2*(1-e)-t by linarith),
      Real.sq_sqrt (show 0 ≤ 2*(1-e) by linarith), mul_nonneg (sub_nonneg.mpr cmp)
        (show 0 ≤ 3-(Real.sqrt (2*(1-e))+Real.sqrt (2*(1-e)-t)) by linarith)]
  have right : 1+t/3 ≤ Real.sqrt (1+t) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold f at root
  linarith only [ht,root,left,right,contact_modulus lo lt]

/-- When the Fourier lengths satisfy equality in the triangle inequality,
the two phases can both be minus one, including at zero leakage. -/
theorem tilt_exclusion_at_root {e t : ℝ} (lo : 0 ≤ e) (lt : e < critical) (ht : 0 ≤ t)
    (root : Real.sqrt (2*(1-e)-t) - Real.sqrt (1+t) - Real.sqrt (2*e) = 0) :
    ∃ D, NullExclusion D ∧ matchLoss (letters4 (family e t)) D = 0 := by
  have hi := lt.trans critical_range.2
  have hz : 0 < Real.sqrt (1+t) := Real.sqrt_pos.mpr (by linarith)
  have m := mode (b:=Real.sqrt (1-e+t)) (c:=Real.sqrt e) hz (by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt lo, Real.sq_sqrt (by linarith)]
    ring)
  have unit : (starRingEnd ℂ) (-1)*(-1)=1 := by simp
  refine ⟨_,complete wave m unit unit,?_⟩
  have zero : (Real.sqrt (2*(1-e)-t) : ℂ) + -1*↑(Real.sqrt (1+t)) + -1*↑(Real.sqrt (2*e)) = 0 := by
    convert congrArg Complex.ofReal root using 1
    push_cast
    ring
  rw [family,exactLoss wave m,zero]
  simp

/-- A common zero-loss tilt exists on the full subcritical interval.
The same tilt works for both budgets and for every binary readout. -/
theorem zero_loss_parameter {e : ℝ} (lo : 0 ≤ e) (lt : e < critical) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ t ≤ 18*(critical-e) ∧
    ∀ ν : Budget, ∀ O : Fin 3 → M 4 4, (∀ j, BinaryObservable (O j)) →
      strategy ν .three e (success O (letters4 (Tilt.family e t))) 0 := by
  obtain ⟨t,ht,hu,b,root⟩ := tilt_root lo lt
  obtain ⟨D,hD,h0⟩ := tilt_exclusion_at_root lo lt ht root
  refine ⟨t,ht,hu,b,fun ν _ ho => ?_⟩
  rw [← h0]
  exact wide_tilt_trial ν lo lt (by linarith) hu ho hD

end
end Birrell.Decode
