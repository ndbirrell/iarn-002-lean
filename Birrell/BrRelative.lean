module

public import Birrell.BrModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem form_derivative (v : Budget) (x y : ℝ) :
    ContDiffAt ℝ 1 (fun p => deficitForm v p x y) contact := by
  have u (w : Budget) : ContDiffAt ℝ 1 (costFor w) contact := (cost_smooth w).of_le (by norm_num)
  have m (w : Budget) : ContDiffAt ℝ 1 (fun p => C (costFor w p)) contact := by
    have nz : S (costFor w contact)/3 ≠ 0 := by
      rw [cost_contact,← C_sq critical_range.1.le critical_range.2.le,C_at_contact];positivity
    have t := u w
    have t' : ContDiffAt ℝ 1 (fun p => S (costFor w p) / 3) contact := by
      unfold S;fun_prop
    exact t'.sqrt nz
  have h : ContDiffAt ℝ 1 biasP contact :=
    (contDiffAt_const).mul
      ((show ContDiffAt ℝ 1 score3 contact from score_smooth.of_le (by norm_num)).sub (contDiffAt_const))
  have r : ContDiffAt ℝ 1 (fun p => Real.sqrt (wtC p)) contact :=
    (show ContDiffAt ℝ 1 wtC contact by unfold wtC;fun_prop).sqrt (by norm_num [wtC,contact])
  have i : ContDiffAt ℝ 1 rad3 contact := by
    unfold rad3
    exact r.div_const (Real.sqrt (3:ℝ))
  have j : ContDiffAt ℝ 1 mid3 contact := by unfold mid3;fun_prop
  have cu := m .mean
  have cc := m .cap
  have k : ContDiffAt ℝ 1 meanDen contact := by unfold meanDen biasC;fun_prop
  have t : ContDiffAt ℝ 1 pairFactor contact := by unfold pairFactor biasC aPair off3;fun_prop
  have lk : ContDiffAt ℝ 1 (fun p => meanNumer p x y) contact := by
    unfold meanNumer kFirst;fun_prop (disch := (rw [P_at_contact];positivity))
  have l := lk.div k (by rw [meanDen_at_contact.1];positivity)
  cases v
  · simpa only [deficitForm,add_zero] using! l
  have ws : ContDiffAt ℝ 1 wtS contact := by
    have t1 : ContDiffAt ℝ 1 wtGap contact := by unfold wtGap wtA wtK;fun_prop
    have t2 : ContDiffAt ℝ 1 wtDisc contact := by unfold wtDisc wtA wtB wtC;fun_prop
    exact (t2.div t1 wt_contact.1.ne').sqrt (div_pos wt_contact.2.1 wt_contact.1).ne'
  have w : ContDiffAt ℝ 1 capDen contact := by
    have a : ContDiffAt ℝ 1 wtA contact := by unfold wtA;fun_prop
    have b : ContDiffAt ℝ 1 wtB contact := by unfold wtB;fun_prop
    have f : ContDiffAt ℝ 1 wtK contact := by unfold wtK;fun_prop
    unfold capDen wtGap;fun_prop
  have ua := u .cap
  have ub := u .mean
  have cm : ContDiffAt ℝ 1 capMultiplier contact := by
    unfold capMultiplier
    fun_prop (disch := (simp only [cost_contact,C_at_contact,capDen_at_contact];positivity))
  simp only [deficitForm]
  apply l.add
  fun_prop

theorem form_polar (v : Budget) (p : Triple) (x y : ℝ) :
    deficitForm v p x y = (x^2-x*y)*deficitForm v p 1 0 +
      (y^2-x*y)*deficitForm v p 0 1+x*y*deficitForm v p 1 1 := by
  cases v <;> simp only [deficitForm,meanNumer] <;> ring

theorem binary_control (v : Budget) (x y : ℝ) : x^2+y^2 ≤ 32*binaryForm v x y := by
  have r : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  have u (p : ℝ) (h : x^2+y^2 ≤ 2*p) :
      x^2+y^2 ≤ 32*(Real.sqrt 2/16*p) := by
    have z : 0 ≤ p := by nlinarith [sq_nonneg x,sq_nonneg y]
    nlinarith [mul_le_mul_of_nonneg_right r z]
  cases v <;> simp only [binaryForm] <;> apply u
  · nlinarith [sq_nonneg (3*x+5*y),sq_nonneg x,sq_nonneg y]
  · nlinarith [sq_nonneg (17*x+28*y),sq_nonneg x,sq_nonneg y]

theorem polar_bound {x y a b c r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) :
    |(x^2-x*y)*a+(y^2-x*y)*b+x*y*c| ≤ 3*r*(x^2+y^2) := by
  have hr := (abs_nonneg _).trans ha
  have q : |x*y| ≤ (x^2+y^2)/2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul (x^2-x*y),abs_mul (y^2-x*y),abs_mul (x*y)]
  have m := (abs_sub (x^2) (x*y)).trans (add_le_add le_rfl q)
  have n := (abs_sub (y^2) (x*y)).trans (add_le_add le_rfl q)
  rw [abs_of_nonneg (sq_nonneg x)] at m
  rw [abs_of_nonneg (sq_nonneg y)] at n
  apply le_trans (add_le_add (add_le_add
    (mul_le_mul m ha (abs_nonneg _) (by positivity))
    (mul_le_mul n hb (abs_nonneg _) (by positivity)))
    (mul_le_mul q hc (abs_nonneg _) (by positivity)))
  nlinarith [mul_nonneg hr (sq_nonneg x),mul_nonneg hr (sq_nonneg y)]

/-- The error is proportional to the binary form itself, including
directions close to the zero-deficit line. -/
theorem relative_binary (v : Budget) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 contact,
      |R (costFor v p)-score3 p-binaryForm v p.1 (off3 p)| ≤
        K*‖p-contact‖*binaryForm v p.1 (off3 p) := by
  let d (p : Triple) (x y : ℝ) := deficitForm v p x y - deficitForm v contact x y
  have h (x y : ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 contact, |d p x y| ≤ r*‖p-contact‖ := by
    obtain ⟨r,hr,e⟩ := ((form_derivative v x y).differentiableAt (by norm_num)).isBigO_sub.exists_pos
    exact ⟨r,hr,by simpa only [d,Real.norm_eq_abs] using e.bound⟩
  obtain ⟨a,ha,u⟩ := h 1 0
  obtain ⟨b,hb,w⟩ := h 0 1
  obtain ⟨c,hc,z⟩ := h 1 1
  let M := a+b+c
  have hm : 0 < M := by unfold M; positivity
  refine ⟨96*M,by positivity,?_⟩
  filter_upwards [u,w,z,deficit_exact] with p g j k q
  rw [q]
  nth_rw 1 [← deficit_contact]
  let x := p.1
  let y := off3 p
  have e : d p x y=(x^2-x*y)*d p 1 0+(y^2-x*y)*d p 0 1+x*y*d p 1 1 := by
    unfold d
    rw [form_polar v p x y,form_polar v contact x y]
    ring
  change |d p x y| ≤ 96*M*‖p-contact‖*binaryForm v x y
  rw [e]
  have l {a r : ℝ} (e : |a| ≤ r*‖p-contact‖) (s : r ≤ M) :
      |a| ≤ M*‖p-contact‖ := e.trans (mul_le_mul_of_nonneg_right s (norm_nonneg _))
  apply le_trans (polar_bound (l g (by unfold M;linarith))
    (l j (by unfold M;linarith)) (l k (by unfold M;linarith)))
  apply le_trans (mul_le_mul_of_nonneg_left (binary_control v x y) (by positivity))
  exact le_of_eq (by ring)

end
end Birrell.Decode
