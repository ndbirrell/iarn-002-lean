module

public import Birrell.BrRelative
public import Birrell.BrOptimal

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

/-- The tangent to the square root at a positive square has an exact
quadratic remainder expressed by the difference of the square roots. -/
private theorem root_error {u v a d : ℝ} (hu : 1/4 ≤ u) (hv : 0 ≤ v) (hw : v ≤ 2)
    (eq : 2*u*v=1) (hl : |a| ≤ 3*d) (hd : d ≤ 1/50) :
    |Real.sqrt (u^2+a) - u - v*a| ≤ 288*d^2 := by
  let z := Real.sqrt (u^2+a)
  have n : 0 ≤ z := Real.sqrt_nonneg _
  have sq : z^2 = u^2+a := Real.sq_sqrt (by nlinarith [(abs_le.mp hl).1])
  have exact_err : z-u-v*a = -v*(z-u)^2 := by
    linear_combination v*sq - (z-u)*eq
  have t : (z-u)^2*(z+u)^2=a^2 := by
    rw [← mul_pow,show (z-u)*(z+u)=a by nlinarith]
  have b : (z-u)^2 ≤ 144*d^2 := by
    have l : (1:ℝ)/16 ≤ (z+u)^2 := by nlinarith
    have i := pow_le_pow_left₀ (abs_nonneg a) hl 2
    rw [sq_abs] at i
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg (z-u))]
  rw [exact_err,abs_mul,abs_neg,abs_of_nonneg hv,abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (z-u))]

private theorem amplitude_local {s x y d : ℝ} (hs : s^2=3) (sn : 0 ≤ s)
    (hx : |x| ≤ d) (hy : |y-1/2| ≤ d) (hd : d ≤ 1/50) :
    |Real.sqrt (1-x+s*y)-Real.sqrt (1+2*x)-Real.sqrt (1-x-s*y) - 3*(y-1/2)| ≤
      864*d^2 := by
  have low : 3/2 ≤ s := by nlinarith
  have high : s ≤ 2 := by nlinarith
  have hdx := abs_le.mp hx
  have hdy := abs_le.mp hy
  have sy := mul_le_mul_of_nonneg_left hdy.1 sn
  have sy' := mul_le_mul_of_nonneg_left hdy.2 sn
  have sd := mul_le_mul_of_nonneg_right high ((abs_nonneg _).trans hx)
  let u := (s+1)/2
  let v := (s-1)/2
  have invariant : 2*u*v=1 := by unfold u v; nlinarith
  have r := root_error (u:=u) (v:=v) (a:=-x+s*(y-1/2)) (by unfold u;linarith)
    (by unfold v;linarith) (by unfold v;linarith) invariant
    (abs_le.mpr (by constructor <;> nlinarith)) hd
  have l := root_error (u:=v) (v:=u) (a:=-x-s*(y-1/2)) (by unfold v;linarith)
    (by unfold u;linarith) (by unfold u;linarith) (by linarith)
    (abs_le.mpr (by constructor <;> nlinarith)) hd
  have c := root_error (u:=1) (v:=1/2) (a:=2*x) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (abs_le.mpr (by constructor <;> linarith)) hd
  rw [show u^2+(-x+s*(y-1/2))=1-x+s*y by unfold u;nlinarith] at r
  rw [show v^2+(-x-s*(y-1/2))=1-x-s*y by unfold v;nlinarith] at l
  rw [one_pow] at c
  have comb : (u+v*(-x+s*(y-1/2)))-(1+1/2*(2*x))-(v+u*(-x-s*(y-1/2)))=
      3*(y-1/2) := by
    unfold u v
    linear_combination (y-1/2)*hs
  rw [abs_le] at l c r ⊢
  constructor <;> linarith only [l,c,r,comb]

theorem amplitude_error : ∃ K : ℝ, 0 < K ∧ ∀ᶠ p : Triple in 𝓝 contact,
    |amplitude p.1 p.2.1 - 3*(p.2.1-1/2)| ≤ K*‖p-contact‖^2 := by
  refine ⟨864,by norm_num,?_⟩
  filter_upwards [Metric.ball_mem_nhds contact (show (0:ℝ) < 1/50 by norm_num)] with p hp
  rw [Metric.mem_ball,dist_eq_norm] at hp
  have x : |p.1| ≤ ‖p-contact‖ := by
    simpa only [Prod.fst_sub,contact,sub_zero,Real.norm_eq_abs] using norm_fst_le (p-contact)
  have y : |p.2.1-1/2| ≤ ‖p-contact‖ :=
    (norm_fst_le (p-contact).2).trans (norm_snd_le _)
  exact amplitude_local (Real.sq_sqrt (by norm_num)) (Real.sqrt_nonneg _) x y hp.le

end
end Birrell.Decode
