module

public import Birrell.CurvChart

/-! Quantitative phase recovery in the nine real coordinates of Paper 1.
The three real equations from the last column of the squared displacement
control all three real parts. The sign of each imaginary part is fixed by
the choice of neighborhood. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

private theorem phase_sqrt {x t : ℝ} (hx : 0 ≤ x) (h : |x*x-1/4| ≤ t) :
    |x-1/2| ≤ 2*t := by
  have r := mul_le_mul_of_nonneg_left (show 1/2 ≤ x+1/2 by linarith)
    (abs_nonneg (x-1/2))
  have s : |x-1/2| * (x+1/2) ≤ t := by
    rw [← abs_of_nonneg (show 0 ≤ x+1/2 by linarith),← abs_mul,
      show (x-1/2)*(x+1/2)=x*x-1/4 by ring]
    exact h
  linarith

private theorem phase_pair {x y a b t : ℝ} (_nt : 0 ≤ t)
    (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) (ha : |a-1/2| ≤ 2*t)
    (hb : |b-1/2| ≤ 2*t) (h : |x*a+y*b| ≤ t) :
    |x+y| ≤ 4*t := by
  have z (u v : ℝ) (hu : |u| ≤ 1/4) (hv : |v-1/2| ≤ 2*t) :
      |u*(v-1/2)| ≤ t/2 := by
    rw [abs_mul]
    linarith [mul_le_mul hu hv (abs_nonneg _) (by norm_num)]
  have r : |x+y| ≤ 2*(|x*a+y*b|+|x*(a-1/2)|+|y*(b-1/2)|) := by
    rw [show x+y=2*(x*a+y*b-x*(a-1/2)-y*(b-1/2)) by ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) (by norm_num)
  linarith [z x a hx ha,z y b hy hb]

private theorem phase_triple {x y z t : ℝ} (a : |x+z| ≤ 4*t) (b : |x+y| ≤ 4*t)
    (c : |y+z| ≤ 4*t) : |x| ≤ 6*t ∧ |y| ≤ 6*t ∧ |z| ≤ 6*t := by
  simp only [abs_le] at *
  rcases a with ⟨_,_⟩
  rcases b with ⟨_,_⟩
  rcases c with ⟨_,_⟩
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem phase_control :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 centerH, ∀ t : ℝ, 0 ≤ t →
      (∀ i l, i ≠ l → |Complex.normSq (chart p i l) - 1/4| ≤ t) →
      (∀ i : Fin 4, i ≠ 3 → ‖((chart p - 1)^2 : M 4 4) i 3‖ ≤ t) →
      ‖p-centerH‖ ≤ K*t := by
  refine ⟨6,by norm_num,?_⟩
  have n : (0:ℝ) ≤ 1/4 := by norm_num
  filter_upwards [Metric.ball_mem_nhds centerH (show (0:ℝ) < 1/4 by norm_num)] with p hp
  have b : ‖p-centerH‖ ≤ 1/4 := (show ‖p-centerH‖ < 1/4 by
    simpa only [Metric.mem_ball,dist_eq_norm] using hp).le
  have box (r : ℝ) (nr : 0 ≤ r) :
      ‖p-centerH‖ ≤ r ↔
      (∀ i, |p.1 i-1/2| ≤ r) ∧ (∀ i, |p.2.1 i| ≤ r) ∧ ∀ i, |p.2.2 i-1/2| ≤ r := by
    simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg nr,centerH,
      Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Real.norm_eq_abs,sub_zero]
  obtain ⟨br,bx,by'⟩ := (box _ n).mp b
  intro t ht hm hs
  have top (i : Fin 3) : |p.1 i - 1/2| ≤ 2*t := by
    apply phase_sqrt (by linarith [(abs_le.mp (br i)).1])
    have h := hm i.castSucc 3 (by fin_cases i <;> decide)
    fin_cases i <;> simpa [chart,Complex.normSq_ofReal] using h
  have pair (i : Fin 4) (hi : i ≠ 3) :
      |(((chart p - 1)^2 : M 4 4) i 3).re| ≤ t :=
    (Complex.abs_re_le_norm _).trans (hs i hi)
  have a := pair 0 (by decide)
  have c := pair 1 (by decide)
  have d := pair 2 (by decide)
  norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_four,chart,Matrix.one_apply] at a c d
  have q0 := phase_pair ht (bx 0) (bx 2) (top 1) (top 2) a
  have q1 := phase_pair ht (bx 0) (bx 1) (top 0) (top 2) c
  have q2 := phase_pair ht (bx 2) (bx 1) (top 0) (top 1) d
  rw [add_comm (p.2.1 2)] at q2
  obtain ⟨f,g,h⟩ := phase_triple q0 q1 q2
  have re (i : Fin 3) : |p.2.1 i| ≤ 6*t := by
    fin_cases i
    · exact f
    · exact g
    · exact h
  apply (box _ (by positivity)).mpr
  refine ⟨fun i => by linarith [top i],re,fun i => ?_⟩
  have off : |p.2.1 i * p.2.1 i + p.2.2 i * p.2.2 i - 1/4| ≤ t := by
    fin_cases i
    · simpa [chart,Complex.normSq_apply] using hm 0 1 (by decide)
    · simpa [chart,Complex.normSq_apply] using hm 1 2 (by decide)
    · simpa [chart,Complex.normSq_apply] using hm 2 0 (by decide)
  have small : |p.2.1 i * p.2.1 i| ≤ 6*t*(1/4) := by
    rw [abs_mul]
    exact mul_le_mul (re i) (bx i) (abs_nonneg _) (by positivity)
  have sq : |p.2.2 i * p.2.2 i - 1/4| ≤ 3*t := by
    rw [show p.2.2 i * p.2.2 i - 1/4 =
        (p.2.1 i * p.2.1 i + p.2.2 i * p.2.2 i - 1/4)-p.2.1 i * p.2.1 i by ring]
    exact (abs_sub _ _).trans (by linarith)
  linarith [phase_sqrt (show 0 ≤ p.2.2 i by linarith [(abs_le.mp (by' i)).1]) sq]

end
end Birrell.Decode
