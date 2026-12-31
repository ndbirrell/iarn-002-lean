module

public import Birrell.ExQuadratic

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Local comparison estimates in the cyclic coordinates. The first
hypothesis is needed only for a lower comparison at one point, and the
second at the minimizer of the inflated quadratic model. -/
def nearForm (v : Budget) (δ γ ε G : ℝ) : Prop :=
  (∃ x y D f : ℝ, D + γ/3*(max f 0)^2 ≤ G ∧
    (1-ε)*binaryForm v x y ≤ D ∧ 3*(kappa*(δ*(1-ε))+y) ≤ f) ∧
  (let y := branchY v γ (δ*(1+ε))
   let x := -shift v*y
   ∃ D f : ℝ, G ≤ D + γ/3*(max f 0)^2 ∧
     D ≤ (1+ε)*binaryForm v x y ∧ f ≤ 3*(kappa*(δ*(1+ε))+y))

theorem kappa_pos : 0 < kappa := by unfold kappa;positivity

theorem coeff_scale (v : Budget) {γ : ℝ} (hg : 0 < γ) :
    0 < gapCoeff v γ ∧ gapCoeff v γ ≤ 4*(γ/(1+γ)) := by
  have ha := alpha_pos v
  have hu : alpha v ≤ 3 := by
    have h : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    cases v <;> simp only [alpha] <;> linarith
  unfold gapCoeff
  constructor
  · positivity
  · field_simp
    nlinarith

theorem rescaled_penalty {γ : ℝ} (_hg : 0 < γ) (a : ℝ) :
    3*γ*(max a 0)^2 = γ/3*(max (3*a) 0)^2 := by
  by_cases h : 0 ≤ a
  · rw [max_eq_left h,max_eq_left (by positivity)];ring
  · rw [max_eq_right (le_of_not_ge h),max_eq_right (by linarith)];ring

theorem penalty_mono {γ a b : ℝ} (hg : 0 < γ) (h : a ≤ b) :
    γ/3*(max a 0)^2 ≤ γ/3*(max b 0)^2 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2)
    (by positivity)

theorem form_sandwich {v : Budget} {δ γ ε G : ℝ} (hg : 0 < γ) (hd : 0 ≤ δ)
    (he : 0 ≤ ε) (hu : ε ≤ 1) (h : nearForm v δ γ ε G) :
    (1-ε)^3 * gapCoeff v γ * δ^2 ≤ G ∧ G ≤ (1+ε)^3 * gapCoeff v γ * δ^2 := by
  have h1 : 0 ≤ 1-ε := by linarith
  have h2 : 0 ≤ 1+ε := by linarith
  obtain ⟨⟨x,y,D,f,c,b,l⟩,u⟩ := h
  constructor
  · have m := (form_minimum v hg (mul_nonneg hd h1)).2 x y |>.1
    rw [localForm,rescaled_penalty hg] at m
    have t := penalty_mono hg l
    have n : 0 ≤ γ/3 * (max f 0)^2 := by positivity
    linarith only [b,c,mul_le_mul_of_nonneg_left m h1,
      mul_le_mul_of_nonneg_left t h1,mul_nonneg he n]
  · obtain ⟨D',f',c',b',l'⟩ := u
    have m := (form_minimum v hg (mul_nonneg hd h2)).1
    rw [localForm,rescaled_penalty hg] at m
    have n : 0 ≤ γ/3*(max f' 0)^2 := by positivity
    linarith only [b',c',congrArg (fun r => (1+ε)*r) m,
      mul_le_mul_of_nonneg_left (penalty_mono hg l') h2,mul_nonneg he n]

/-- Relative error in the binary quadratic form and additive error in the
exclusion amplitude give a cubic remainder with the full penalty factor.
No lower bound on γ or upper bound on γ enters this implication. -/
theorem cubic_transfer {v : Budget} {δ γ M G : ℝ} (hg : 0 < γ) (hd : 0 ≤ δ)
    (hm : 0 ≤ M) (hu : M*δ ≤ 1) (h : nearForm v δ γ (M*δ) G) :
    |G-gapCoeff v γ*δ^2| ≤ (28*M)*(γ/(1+γ))*δ^3 := by
  let ε := M*δ
  have he : 0 ≤ ε := mul_nonneg hm hd
  change ε ≤ 1 at hu
  obtain ⟨a,b⟩ := form_sandwich hg hd he hu h
  obtain ⟨lo,hi⟩ := coeff_scale v hg
  have el : 1-7*ε ≤ (1-ε)^3 := by
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hu)]
  have eu : (1+ε)^3 ≤ 1+7*ε := by
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hu)]
  have z := mul_le_mul_of_nonneg_left hi (show 0 ≤ 7*ε*δ^2 by positivity)
  change (1-ε)^3 * gapCoeff v γ * δ^2 ≤ G at a
  change G ≤ (1+ε)^3 * gapCoeff v γ * δ^2 at b
  have q : 28*M*(γ/(1+γ))*δ^3 = 7*ε*δ^2*(4*(γ/(1+γ))) := by unfold ε;ring
  rw [q,abs_le]
  constructor
  · linarith only [a,z,mul_le_mul_of_nonneg_right el (show 0 ≤ gapCoeff v γ*δ^2 by positivity)]
  · linarith only [b,z,mul_le_mul_of_nonneg_right eu (show 0 ≤ gapCoeff v γ*δ^2 by positivity)]

end
end Birrell.Decode
