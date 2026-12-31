module

public import Birrell.CrossPlane

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


def zRad (b : ℝ) := Real.sqrt ((4-(b-1)^2)/3)
def zProd (b : ℝ) := Real.sqrt (b*(3-b))
def zeroScore (b : ℝ) := 1/2+zRad b/4-(1-2/3*zProd b)/5

theorem zero_link (ν : Budget) (B : ℝ) : link ν 0 B 0 = Real.sqrt B := by
  cases ν <;> simp [link,meanLink,capLink]

theorem zero_value (ν : Budget) {B : ℝ} (bl : 0.33 ≤ B) (br : B ≤ 2.4) :
    planeValue ν 0 B 0 = zeroScore B := by
  have s : region ν 0 B 0 := ⟨bl,br,le_rfl,by cases ν <;> norm_num [limit]⟩
  obtain ⟨c,g,_⟩ := plane_choice le_rfl critical_range.1.le s
  have b0 : 0 ≤ B := by linarith
  have a0 : 0 ≤ 3-B := by linarith
  rw [zero_link] at g
  obtain ⟨_,eq,w⟩ := evaluation g bl br le_rfl (by linarith) (Real.sq_sqrt b0).le
  obtain ⟨ec,ek,ea⟩ := coefficients B 0 (Real.sqrt B)
  rw [Real.sq_sqrt b0] at ec ek ea
  have k : coeffK B 0 (B/3)=0 := by unfold coeffK;ring
  have a : coeffA B 0 (B/3)=0 := by unfold coeffA;ring
  have t : biasP (point B 0 (Real.sqrt B)) ^ 2 = (4-(B-1)^2)/3 := by
    rw [eq,ec,ea,ek,a,k]
    simp only [coeffC,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,add_zero,Real.sqrt_zero]
    ring
  rw [planeValue,zero_link,w,t,sub_zero,Real.sqrt_zero,sub_zero,max_eq_left (abs_nonneg _),
    sq_abs,sub_sq (Real.sqrt (3-B)),Real.sq_sqrt a0,Real.sq_sqrt b0,zeroScore,zProd,Real.sqrt_mul b0,zRad]
  ring

private theorem rad_sq {b : ℝ} (h : b ∈ Set.Icc (0.33:ℝ) 2.4) :
    zRad b ^ 2 = (4-(b-1)^2)/3 := by
  apply Real.sq_sqrt
  nlinarith [h.1,h.2]

private theorem prod_sq {b : ℝ} (h : b ∈ Set.Icc (0.33:ℝ) 2.4) :
    zProd b ^ 2 = b*(3-b) :=
  Real.sq_sqrt (mul_nonneg (by linarith [h.1]) (by linarith [h.2]))

/-- Strict concavity holds throughout the retained zero-cost slice. -/
theorem zero_strict : StrictConcaveOn ℝ (Set.Icc (0.33:ℝ) 2.4) zeroScore := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy ne a b ha hb hab
  have h := (convex_Icc (0.33:ℝ) 2.4) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at h ⊢
  have pos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  have expand (u v : ℝ) :
      (a*u+b*v)^2 = a*u^2+b*v^2-a*b*(u-v)^2 := by
    linear_combination (a*u^2+b*v^2)*hab
  have r : a*zRad x+b*zRad y < zRad (a*x+b*y) := by
    apply lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ zRad (a*x+b*y) from Real.sqrt_nonneg _)
    rw [expand,rad_sq hx,rad_sq hy,rad_sq h,show a*x+b*y-1=a*(x-1)+b*(y-1) by linarith,
      expand,show x-1-(y-1)=x-y by ring]
    linarith only [hab,pos,mul_nonneg (mul_pos ha hb).le (sq_nonneg (zRad x-zRad y))]
  have p : a*zProd x+b*zProd y < zProd (a*x+b*y) := by
    apply lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ zProd (a*x+b*y) from Real.sqrt_nonneg _)
    rw [expand,prod_sq hx,prod_sq hy,prod_sq h,show
      (a*x+b*y)*(3-(a*x+b*y))=3*(a*x+b*y)-(a*x+b*y)^2 by ring,expand]
    linarith only [pos,mul_nonneg (mul_pos ha hb).le (sq_nonneg (zProd x-zProd y))]
  unfold zeroScore
  linarith only [p,r,hab]

private def station (x : ℝ) : ℝ :=
  144*(3-2*x)^2*((4-(x-1)^2)/3)-225*(x-1)^2*(x*(3-x))

private theorem maximum_at {x : ℝ} (hx : x ∈ Set.Icc (1.27615584:ℝ) 1.27615586)
    (hz : station x=0) {y : ℝ} (hy : y ∈ Set.Icc (0.33:ℝ) 2.4) (hne : y ≠ x) :
    zeroScore y < zeroScore x := by
  have ix : x ∈ Set.Icc (0.33:ℝ) 2.4 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have r : 0 < zRad x := Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])
  have p : 0 < zProd x := Real.sqrt_pos.mpr
    (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have eq : 12*(3-2*x)*zRad x = 15*(x-1)*zProd x := by
    have eq2 : (12*(3-2*x)*zRad x)^2 = (15*(x-1)*zProd x)^2 := by
      rw [mul_pow,mul_pow (15*(x-1)),rad_sq ix,prod_sq ix]
      unfold station at hz
      linarith only [hz]
    have n1 : 0 < 3-2*x := by linarith [hx.2]
    have n2 : 0 < x-1 := by linarith [hx.1]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp eq2
  have r1 : 2*zRad x*(zRad y-zRad x) < -2*(x-1)*(y-x)/3 := by
    linarith only [rad_sq ix,rad_sq hy,sq_nonneg (zRad y-zRad x),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have p1 : 2*zProd x*(zProd y-zProd x) ≤ (3-2*x)*(y-x) := by
    linarith only [prod_sq ix,prod_sq hy,sq_nonneg (zProd y-zProd x),sq_nonneg (y-x)]
  apply lt_of_mul_lt_mul_left _ (mul_pos p r).le
  unfold zeroScore
  linarith only [mul_lt_mul_of_pos_left r1 p,mul_le_mul_of_nonneg_left p1 r.le,
    congrArg (fun t => t*(y-x)) eq]

/-- The zero-leakage maximizer, localized with exact rational endpoints. -/
theorem zero_maximum :
    ∃ x ∈ Set.Icc (1.27615584:ℝ) 1.27615586, ∀ y ∈ Set.Icc (0.33:ℝ) 2.4,
      y ≠ x → zeroScore y < zeroScore x := by
  have h : Continuous station := by unfold station; fun_prop
  obtain ⟨x,hx,f⟩ := intermediate_value_Icc'
    (by norm_num : (1.27615584:ℝ) ≤ 1.27615586) h.continuousOn
    (show (0:ℝ) ∈ Set.Icc (station 1.27615586) (station 1.27615584) by
      norm_num [station,Set.mem_Icc])
  exact ⟨x,hx,fun _ hy ne => maximum_at hx f hy ne⟩

end
end Birrell.Decode.Cross
