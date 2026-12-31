module

public import Birrell.CubicStatement

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-- A zero-loss strategy at every nonnegative budget. The first two
inputs are orthogonal states in the monitored plane, and the two effects
test the opposite states. The binary observables can be taken to be zero. -/
theorem elementary_strategy (v : Budget) {e : ℝ} (lo : 0 ≤ e) :
    strategy v .three e (1/2) 0 := by
  let P : M 2 2 := Matrix.diagonal ![1,0]
  let Q : M 2 2 := Matrix.diagonal ![0,1]
  have p : Density P := by
    constructor
    · apply posSemidef_diagonal_iff.mpr
      intro i
      fin_cases i <;> simp
    · simp [P,Matrix.trace,Fin.sum_univ_two]
  have q : Density Q := by
    constructor
    · apply posSemidef_diagonal_iff.mpr
      intro i
      fin_cases i <;> simp
    · simp [Q,Matrix.trace,Fin.sum_univ_two]
  have sum : P+Q=1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [P,Q]
  have pq : P*Q=0 := by
    rw [show P*Q=Matrix.diagonal (fun i : Fin 2 => (![(1:ℂ),0] i)*(![0,1] i)) from
      diagonal_mul_diagonal _ _]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp
  have qp : Q*P=0 := by
    have h := congrArg Matrix.conjTranspose pq
    simpa only [conjTranspose_mul,p.1.isHermitian.eq,q.1.isHermitian.eq,
      conjTranspose_zero] using h
  let ρ : Fin 4 → M 2 2 := ![Q,P,Q,P]
  let D : Fin 4 → M 2 2 := ![P,Q,0,0]
  have h (i) : Density (ρ i) := by
    fin_cases i <;> first | exact p | exact q
  apply trial.single (c:=0) _ lo
  refine ⟨2,ρ,1,(fun _ => 0),D,h,?_,?_,fun _ => ⟨isHermitian_zero,by simp⟩,?_,?_,?_,?_,?_⟩
  · constructor
    · change (1:M 2 2)*1=1;simp
    · change (1:M 2 2)ᴴ=1;simp
  · simp
  · refine ⟨?_,?_,fun _ => ⟨3,rfl⟩⟩
    · intro i
      fin_cases i <;> first | exact p.1 | exact q.1 | exact Matrix.PosSemidef.zero
    · simp [D,Fin.sum_univ_four,sum]
  · intro _ i
    simpa [(h i).2] using lo
  · norm_num [paperCost,Matrix.trace_sum,fun i => (h i).2]
  · simp [success,response]
  · simp [matchLoss,Fin.sum_univ_four,D,ρ,pq,qp]

/-- An explicit order bound from zero leakage to the critical point.
The radius restriction in uniform_order can be dropped, using a trivial
strategy once the displacement is at least 1/216. -/
theorem uniform_order_all (v : Budget) {e γ : ℝ}
    (lo : 0 ≤ e) (hi : e ≤ critical) (hg : 0 < γ) :
    γ/(1+γ)*(critical-e)^2/120000 ≤ optimizedGap v e γ ∧
    optimizedGap v e γ ≤ 24000000*(γ/(1+γ))*(critical-e)^2 := by
  have h := hi.trans critical_range.2.le
  rcases hi.eq_or_lt with rfl|lt
  · rw [theorem3_above v le_rfl h hg];norm_num
  by_cases small : critical-e < 1/216
  · exact uniform_order v lo lt small hg
  have t := score_bound (elementary_strategy v lo) lo h hg
  have c : C e ≤ 1 := by
    have k := C_sq lo h
    unfold S at k
    nlinarith [sq_nonneg (1-2*e)]
  have u : optimizedGap v e γ ≤ 23328*(critical-e)^2 := by
    unfold optimizedGap R
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/216) (le_of_not_gt small) 2
    linarith
  refine ⟨quadratic_lower v lo lt hg,?_⟩
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [quadratic_upper v lo lt hg,mul_le_mul_of_nonneg_left u hg.le,
    mul_nonneg hg.le (sq_nonneg (critical-e))]

end
end Birrell.Decode
