module

public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The quadratic forms from Paper 1, Appendix B. These are functions
of the local coordinates, defined independently of the physical optimum. -/
def binaryForm (v : Budget) (x y : ℝ) : ℝ :=
  Real.sqrt 2/16 * (match v with
  | .mean => 38*x^2/3 + 40*x*y + 36*y^2
  | .cap => 18*x^2 + 56*x*y + 48*y^2)

def alpha : Budget → ℝ
  | .mean => 21*Real.sqrt 2/76
  | .cap => 5*Real.sqrt 2/18

def shift : Budget → ℝ
  | .mean => 30/19
  | .cap => 14/9

def curvature : Budget → ℝ
  | .mean => 19*Real.sqrt 2/24
  | .cap => 9*Real.sqrt 2/8

def kappa := 2/Real.sqrt 3
def gapCoeff (v : Budget) (γ : ℝ) := 4*γ*alpha v/(alpha v + 3*γ)
def branchY (v : Budget) (γ δ : ℝ) := -(3*γ*kappa*δ)/(alpha v + 3*γ)
def localForm (v : Budget) (γ δ x y : ℝ) :=
  binaryForm v x y + 3*γ*(max (kappa*δ+y) 0)^2

theorem alpha_pos (v : Budget) : 0 < alpha v := by
  cases v <;> simp only [alpha] <;> positivity

theorem form_split (v : Budget) (x y : ℝ) :
    binaryForm v x y = curvature v*(x+shift v*y)^2 + alpha v*y^2 := by
  cases v <;> simp only [binaryForm,curvature,shift,alpha] <;> ring

theorem form_minimum (v : Budget) {γ δ : ℝ} (hg : 0 < γ) (hd : 0 ≤ δ) :
    let y₀ := branchY v γ δ
    let x₀ := -shift v*y₀
    localForm v γ δ x₀ y₀ = gapCoeff v γ*δ^2 ∧
    ∀ x y, gapCoeff v γ*δ^2 ≤ localForm v γ δ x y ∧
      (localForm v γ δ x y = gapCoeff v γ*δ^2 ↔ x=x₀ ∧ y=y₀) := by
  let a := alpha v
  let b := curvature v
  let u := branchY v γ δ
  have ha : 0 < a := alpha_pos v
  have hb : 0 < b := by cases v <;> simp only [b,curvature] <;> positivity
  have hk : 0 < kappa := by unfold kappa; positivity
  have sq : kappa^2 = 4/3 := by
    rw [kappa,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have eq : (a+3*γ)*u = -(3*γ*kappa*δ) :=
    mul_div_cancel₀ _ (show a+3*γ ≠ 0 by positivity)
  have np : 0 ≤ kappa*δ+u := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < a+3*γ by positivity)
    nlinarith [show 0 ≤ a*kappa*δ by positivity]
  have val : a*u^2 + 3*γ*(kappa*δ+u)^2 = gapCoeff v γ*δ^2 := by
    change _ = 4*γ*a/(a+3*γ)*δ^2
    field_simp
    linear_combination (a*u+3*γ*u+3*γ*kappa*δ)*eq + 3*γ*a*δ^2*sq
  have exactval : localForm v γ δ (-shift v*u) u = gapCoeff v γ*δ^2 := by
    rw [localForm,form_split,max_eq_left np,show -shift v*u+shift v*u=0 by ring]
    simpa [a] using val
  refine ⟨exactval,fun x y => ?_⟩
  have lb : 2*(kappa*δ+u)*(kappa*δ+y)-(kappa*δ+u)^2 ≤ (max (kappa*δ+y) 0)^2 := by
    nlinarith [sq_nonneg (max (kappa*δ+y) 0-(kappa*δ+u)),
      mul_le_mul_of_nonneg_left (le_max_left (kappa*δ+y) 0) np]
  have g : b*(x+shift v*y)^2 + a*(y-u)^2 ≤ localForm v γ δ x y - gapCoeff v γ*δ^2 := by
    rw [localForm,form_split,← val]
    change _ ≤ b*_ + a*_ + _ - _
    nlinarith only [mul_le_mul_of_nonneg_left lb (show 0 ≤ 3*γ by positivity),
      congrArg (fun z => z*(y-u)) eq]
  have hy := mul_nonneg ha.le (sq_nonneg (y-u))
  have hx := mul_nonneg hb.le (sq_nonneg (x+shift v*y))
  refine ⟨by linarith,?_,?_⟩
  · intro t
    have e : y=u := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show a*(y-u)^2=0 by linarith)).resolve_left ha.ne'))
    have f : x+shift v*y=0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show b*(x+shift v*y)^2=0 by linarith)).resolve_left hb.ne')
    exact ⟨by change x = -shift v*u;rw [← e];linarith,e⟩
  · rintro ⟨rfl,rfl⟩;exact exactval

theorem gapCoeff_order {γ : ℝ} (hg : 0 < γ) : gapCoeff .mean γ < gapCoeff .cap γ := by
  have h : alpha .mean < alpha .cap := by
    simp only [alpha]
    linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)]
  rw [gapCoeff,gapCoeff,div_lt_div_iff₀ (by have := alpha_pos .mean;positivity)
    (by have := alpha_pos .cap;positivity)]
  linarith [mul_lt_mul_of_pos_left h (show 0 < γ^2 by positivity)]

end
end Birrell.Decode
