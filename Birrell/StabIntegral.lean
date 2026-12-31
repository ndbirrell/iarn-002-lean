module

public import Birrell.StabPoint
public import Birrell.StabModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

variable {ν : Budget} {k : ℕ} {e c K N : ℝ} {v : Fin 3 → ℝ}

/-- Conditioning on the seed. Linearity in both the responses and
the plane cost allows the same tangent inequality after refinement. -/
theorem refinedSeed.estimate (h : refinedSeed ν k e c v N)
    (hi : e ≤ 1/2) (hk : 0 ≤ K) (hf : frameControl k e K) :
    N ≤ K*margin e (fun _ => C e) v c := by
  obtain ⟨_,_,ρ,P,O,s,r,_,hp,hr,ho,_,ht,rfl,rfl,rfl⟩ := h
  rw [paper_cost_eq,margin_average s.weight_total s.mixture,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hf.draw hi hk hp hr.le ho (s.normalized x) (ht x))
    (s.weight_nonneg x)

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Fin 3 → ℝ} {cost u : Ω → ℝ}

theorem expected_margin (e : ℝ) (t : Fin 3 → ℝ)
    (ib : ∀ j, Integrable (fun w => b w j) μ) (ic : Integrable cost μ) :
    Integrable (fun w => margin e t (b w) (cost w)) μ ∧
    (∫ w, margin e t (b w) (cost w) ∂μ) = margin e t (avg μ b) (∫ w,cost w ∂μ) := by
  have it (j) (_ : j ∈ Finset.univ) := (ib j).const_mul (t j)
  have ia : Integrable (fun w => S e + (∑ j, (t j)^2) - 2*(∑ j, t j*b w j)) μ :=
    (integrable_const (S e + ∑ j, (t j)^2) (μ:=μ)).sub ((integrable_finsetSum _ it).const_mul 2)
  have iz : Integrable (fun w => 8*(1-2*e)*(cost w-e)) μ :=
    (ic.sub (integrable_const e)).const_mul (8*(1-2*e))
  refine ⟨ia.add iz,?_⟩
  unfold margin
  rw [integral_add ia iz,integral_sub (integrable_const _) ((integrable_finsetSum _ it).const_mul _),
    integral_const_mul,integral_finsetSum _ it,integral_const_mul,integral_sub ic (integrable_const _)]
  simp [avg,integral_const_mul]

/-- Arbitrary shared randomness. Integrability of the measured error
follows by domination. The proof uses only an expected cost bound. -/
theorem stability_integral (lo : 0 ≤ e) (hi : e ≤ 1/2) (hk : 0 ≤ K)
    (hf : frameControl k e K)
    (ic : Integrable cost μ) (ib : ∀ j, Integrable (fun w => b w j) μ)
    (meas : AEStronglyMeasurable u μ)
    (hs : ∀ᵐ w ∂μ, refinedSeed ν k e (cost w) (b w) (u w))
    (bd : ν = .mean → (∫ w,cost w ∂μ) ≤ e) :
    Integrable u μ ∧ (∫ w,u w ∂μ) ≤ K*stabilityDeficit e (avg μ b) := by
  have hc : (∫ w,cost w ∂μ) ≤ e := by
    cases ν with
    | mean => exact bd rfl
    | cap => simpa using integral_mono_ae ic (integrable_const e) (hs.mono fun _ h => h.cap)
  let t := fun _ : Fin 3 => C e
  obtain ⟨i,g⟩ := expected_margin e t ib ic
  have a : ∀ᵐ w ∂μ, u w ≤ K*margin e t (b w) (cost w) :=
    hs.mono (fun _ h => h.estimate hi hk hf)
  have iu : Integrable u μ := by
    apply (i.const_mul K).mono meas
    filter_upwards [hs,a] with w h z
    rw [Real.norm_eq_abs,abs_of_nonneg h.nonneg,Real.norm_eq_abs]
    exact z.trans (le_abs_self _)
  refine ⟨iu,?_⟩
  have l := integral_mono_ae iu (i.const_mul K) a
  rw [integral_const_mul,g] at l
  rw [← margin_deficit lo hi]
  apply l.trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub hc le_rfl) (by linarith : 0 ≤ 8*(1-2*e)))) hk

end

theorem refinedLaw.estimate (h : refinedLaw ν k e v N)
    (lo : 0 ≤ e) (hi : e ≤ 1/2) (hk : 0 ≤ K) (hf : frameControl k e K) :
    N ≤ K*stabilityDeficit e v := by
  obtain ⟨Ω,_,μ,_,x,b,u,ic,ib,meas,hs,bd,rfl,rfl⟩ := h
  exact (stability_integral lo hi hk hf ic ib meas hs bd).2

/-- Paper 1, Theorem 2, stability on the entire closed interval [0,E]. -/
theorem stability_upper (ν : Budget) {E : ℝ} (hi : E < 1/2) :
    admissibleStability ν E (stabK E) := by
  intro e lo le b u h
  exact h.estimate lo (le.trans hi.le) (sq_nonneg _) (magnitude_frame lo le hi)

/-- Paper 1, squared-overlap corollary, including e = 1/2. -/
theorem stability_squared (lo : 0 ≤ e) (hi : e ≤ 1/2) (h : refinedLaw ν 2 e v N) :
    N ≤ 4128*stabilityDeficit e v :=
  h.estimate lo hi (by norm_num) (squared_frame lo hi)

end
end Birrell.Decode
