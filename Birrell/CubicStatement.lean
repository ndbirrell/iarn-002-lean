module

public import Birrell.CubicTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-- Full statement of Paper 1, Theorem 3. The global part holds up to
the endpoint e = 1/2. The last clause has a single interval and constant
for both budgets and for the entire positive penalty axis. -/
theorem theorem3 :
    (∀ (v : Budget) (e : ℝ), 0 ≤ e → e ≤ 1/2 →
      (∀ γ : ℝ, 0 < γ → optimum v .four e γ = R e) ∧
      IsLeast {l | strategy v .three e (R e) l} (L3 e) ∧
      (∀ γ : ℝ, 0 < γ →
        (e < critical → 0 < optimizedGap v e γ ∧ optimizedGap v e γ < γ*L3 e) ∧
        (critical ≤ e → optimizedGap v e γ = 0)) ∧
      Tendsto (fun γ => optimizedGap v e γ/γ) (𝓝[>] 0) (𝓝 (L3 e))) ∧
    ∃ δ₀ M : ℝ, 0 < δ₀ ∧ 0 ≤ M ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      |optimizedGap v (critical-δ) γ - gapCoeff v γ * δ^2| ≤ M*γ*δ^3/(1+γ) ∧
      ∃ c : Choice v (critical-δ), IsGreatest (attainable v .three (critical-δ) γ) (c.value γ) := by
  constructor
  · intro v e lo hi
    exact ⟨fun _ hg => theorem3_four v lo hi hg,theorem3_loss v lo hi,
      fun _ hg => ⟨fun lt => theorem3_below v lo lt hg,fun le => theorem3_above v le hi hg⟩,
      theorem3_limit v lo hi⟩
  obtain ⟨r,M,hr,hm,h⟩ := theorem3_uniform
  refine ⟨r,M,hr,hm,?_⟩
  intro v δ γ hd hu hg
  rw [show M*γ*δ^3/(1+γ)=M*(γ/(1+γ))*δ^3 by ring]
  exact h v δ γ hd hu hg

/-- The leading coefficient is bounded below by a fixed positive
multiple of the penalty factor for both budgets. -/
theorem coefficient_scale_lower (v : Budget) {γ : ℝ} (hg : 0 < γ) :
    7*Real.sqrt 2/19*(γ/(1+γ)) ≤ gapCoeff v γ := by
  suffices h : 7*Real.sqrt 2/19*(γ/(1+γ)) ≤ gapCoeff .mean γ by
    cases v with
    | mean => exact h
    | cap => exact h.trans (gapCoeff_order hg).le
  have a := alpha_pos .mean
  have k : alpha .mean ≤ 3 := by
    have s : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
    unfold alpha;linarith
  rw [show 7*Real.sqrt 2/19 = 4*alpha .mean/3 by rw [alpha];ring,gapCoeff]
  field_simp
  linarith

/-- The penalty factor in the cubic bound gives a relative error estimate
even along sequences of penalties tending to zero or to infinity. -/
theorem theorem3_relative :
    ∃ δ₀ B : ℝ, 0 < δ₀ ∧ 0 ≤ B ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      |optimizedGap v (critical-δ) γ/(gapCoeff v γ*δ^2)-1| ≤ B*δ := by
  obtain ⟨r,M,hr,hm,h⟩ := theorem3_uniform
  let a := 7*Real.sqrt 2/19
  have ha : 0 < a := by unfold a;positivity
  refine ⟨r,M/a,hr,by positivity,?_⟩
  intro v δ γ hd hu hg
  have cp := (coeff_scale v hg).1
  have d : 0 < gapCoeff v γ*δ^2 := by positivity
  rw [div_sub_one d.ne',abs_div,abs_of_pos d,div_le_iff₀ d]
  apply (h v δ γ hd hu hg).1.trans
  calc
    M*(γ/(1+γ))*δ^3 = M/a*δ*(a*(γ/(1+γ))*δ^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (coefficient_scale_lower v hg) (sq_nonneg δ)) (by positivity)

/-- For each fixed penalty, imposing the four separate caps strictly
decreases the three-outcome optimum just below contact. -/
theorem separate_caps_strict {γ : ℝ} (hg : 0 < γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      optimum .cap .three (critical-δ) γ < optimum .mean .three (critical-δ) γ := by
  obtain ⟨d,M,hd,hm,h⟩ := theorem3_uniform
  have g := gapCoeff_order hg
  let a := M*(γ/(1+γ))
  have ha : 0 ≤ a := by unfold a;positivity
  have q : 0 < gapCoeff .cap γ-gapCoeff .mean γ := sub_pos.mpr g
  refine ⟨min d ((gapCoeff .cap γ-gapCoeff .mean γ)/(1+2*a)),by positivity,?_⟩
  intro δ hp hu
  obtain ⟨ht,k⟩ := lt_min_iff.mp hu
  have j := (lt_div_iff₀ (by positivity)).mp k
  have z := mul_lt_mul_of_pos_right (show 2*a*δ < gapCoeff .cap γ-gapCoeff .mean γ by linarith)
    (pow_pos hp 2)
  have b := (abs_le.mp (h .cap δ γ hp ht hg).1).1
  have c := (abs_le.mp (h .mean δ γ hp ht hg).1).2
  unfold optimizedGap at b c
  unfold a at z
  linarith only [b,c,z]

end
end Birrell.Decode
