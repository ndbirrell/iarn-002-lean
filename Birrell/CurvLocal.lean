module

public import Birrell.CurvCentre
public import Birrell.CurvPhase
public import Birrell.CurvResidual
public import Birrell.CurvHessian

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

def contactPair : ℝ × ℝ := (tangentSlope critical,0)

theorem slack_eq {p : Chart} (hp : tube (chart p)) :
    ∃ q, let A := CFC.sqrt (priorGram (chart p))
         0 ≤ penalty A q ∧
         penalty A q = 12*C critical * (onChart contactPair p - onChart contactPair centerH) ∧
         (∀ i l, i ≠ l → |Complex.normSq (chart p i l)-1/4| ≤ 224*Real.sqrt (penalty A q)) ∧
         (∀ i : Fin 4, i≠3 → ‖((chart p-1)^2 : Mat) i 3‖ ≤ 224*Real.sqrt (penalty A q)) := by
  let A := CFC.sqrt (priorGram (chart p))
  obtain ⟨ha,e⟩ := tube_prior (chart_herm p) (chart_diag p) hp
  have f : Aᴴ*A=priorGram (chart p) := e
  have g : fullGram A=chart p := by rw [fullGram,f,priorGram,smul_smul];norm_num
  obtain ⟨q,a,b,V,ho,h⟩ := gram_spectrum ha
  obtain ⟨hn,c⟩ := control ha ho h
  have hq := tail_spec hp ho (f.symm.trans h)
  refine ⟨q,hn,?_,fun i l il => ?_,fun i hi => ?_⟩
  · have cp := C_pos critical_range.1.le critical_range.2.le
    have s : rawScore (chart p)=best A := rfl
    simp only [onChart,contactPair,functional,weighted_zero,chart_center,centre_values.1,
      centre_values.2,hq,s,penalty,slack,tangentSlope]
    field_simp
    ring
  · have eq : Complex.normSq (chart p i l) = overlap A i l := by
      rw [← g,fullGram,Matrix.smul_apply,smul_eq_mul,map_mul,overlap]
      norm_num
    rw [eq]
    exact (c.pair i l il).trans (mul_le_mul_of_nonneg_right (by norm_num) c.nonneg)
  · dsimp [A] at g
    simpa only [g] using c.residual ho h i 3 hi

theorem chart_growth :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ x in 𝓝 centerH,
      k * ‖x-centerH‖^2 ≤ onChart contactPair x - onChart contactPair centerH := by
  obtain ⟨K,hk,hs⟩ := phase_control
  have cp := C_pos critical_range.1.le critical_range.2.le
  refine ⟨1/((K*224)^2*(12*C critical)),by positivity,?_⟩
  have h : ∀ᶠ p in 𝓝 centerH, tube (chart p) :=
    chart_cont.continuousAt.eventually (tube_open.mem_nhds
      (show tube (chart centerH) by rw [chart_center];exact centre_mem))
  filter_upwards [hs,h] with p phase hp
  obtain ⟨q,nn,z,entries,col⟩ := slack_eq hp
  have b := pow_le_pow_left₀ (norm_nonneg _) (phase _ (by positivity) entries col) 2
  rw [← mul_assoc,mul_pow,Real.sq_sqrt nn,z] at b
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Paper 1, Lemma "Curvature near contact". All nine phase-fixed real
coordinates are varied. The common neighborhood also allows variations
of the supporting slope and of the fourth-label weight. -/
theorem local_curvature :
    ∃ μ ε : ℝ, 0<μ ∧ 0<ε ∧ ∀ᶠ p in 𝓝 contactPair,
      (∀ x ∈ Metric.ball centerH ε, ∀ v,
        μ*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (onChart p)) x v v) ∧
      ConvexOn ℝ (Metric.ball centerH ε) (onChart p) := by
  obtain ⟨k,hk,b⟩ := chart_growth
  exact uniform_curvature (f:=onChart) (chart_smooth_at _) hk b

end
end Birrell.Decode
