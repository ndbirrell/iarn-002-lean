module

public import Birrell.BrCostBlock

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4
namespace Cost
set_option maxHeartbeats 2800000

def link (p : Triple) (τ : ℝ) := Real.sqrt (1-τ) * Real.sqrt (1+3*τ) * p.2.2

theorem cyclic_shift (p : Triple) {τ : ℝ} (hl : 0 ≤ 1-τ) (hr : 0 ≤ 1+3*τ) :
    weightedH τ (chart (replicate3 p)) - 1 =
    cyclicMat (-τ) ((1-τ)*p.1) ((1-τ)*p.2.1) (link p τ) (3*τ) := by
  have ha : ((Real.sqrt (1-τ):ℝ):ℂ)^2 = ↑(1-τ:ℝ) := by exact_mod_cast Real.sq_sqrt hl
  have hb : ((Real.sqrt (1+3*τ):ℝ):ℂ)^2 = ↑(1+3*τ:ℝ) := by exact_mod_cast Real.sq_sqrt hr
  push_cast at ha hb
  ext i j : 2
  simp only [weightedH,scaled,Matrix.sub_apply,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [wt,chart,replicate3,link,cyclicMat,show 1-τ+4*τ=1+3*τ by ring]
  all_goals ring_nf at ha hb
  all_goals ring_nf
  all_goals simp only [ha,hb]
  all_goals ring1

theorem radius (p : Triple) {τ : ℝ} (hl : 0 < 1-τ) (hr : 0 < 1+3*τ) :
    (Real.sqrt (wtRad p τ))^2=((1-τ)*p.1-2*τ)^2+(d*link p τ)^2 := by
  unfold link
  rw [mul_pow d,dsq,mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hr.le]
  unfold wtRad
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem formula (p : Triple) (τ : ℝ) (hl : 0 < 1-τ) (hr : 0 < 1+3*τ)
    (hr' : 0 < p.2.2) (h₁ : 0 < -τ-(1-τ)*p.1+d*((1-τ)*p.2.1))
    (h₂ : -τ-(1-τ)*p.1-d*((1-τ)*p.2.1) < 0)
    (h₃ : 0 < τ+(1-τ)*p.1+Real.sqrt (wtRad p τ))
    (h₄ : τ+(1-τ)*p.1-Real.sqrt (wtRad p τ) < 0) :
    tailCost (weightedH τ (chart (replicate3 p))) = wtCost p τ := by
  have hw : 0<d*link p τ := by unfold d link; positivity
  rw [tailCost,cyclic_shift p hl.le hr.le,
    trace_norm (by ring) (by ring) hw (radius p hl hr) h₁.le h₂.le h₃.le h₄.le]
  unfold wtCost wtK d
  ring


end Cost

/-- For cyclic matrices in the contact neighbourhood, the trace-norm
formula for the two lowest weighted eigenvalues is exactly the
scalar formula of Paper 1, including variation of the fourth weight. -/
theorem cyclic_tail :
    ∀ᶠ z : Triple × ℝ in 𝓝 (contact,0),
      tailCost (weightedH z.2 (chart (replicate3 z.1))) = wtCost z.1 z.2 := by
  let S := {z : Triple × ℝ |
      0 < 1-z.2 ∧ 0 < 1+3*z.2 ∧ 0 < z.1.2.2 ∧
      0 < -z.2-(1-z.2)*z.1.1+Cost.d*((1-z.2)*z.1.2.1) ∧
      -z.2-(1-z.2)*z.1.1-Cost.d*((1-z.2)*z.1.2.1) < 0 ∧
      0 < z.2+(1-z.2)*z.1.1+Real.sqrt (wtRad z.1 z.2) ∧
      z.2+(1-z.2)*z.1.1-Real.sqrt (wtRad z.1 z.2) < 0}
  have op : IsOpen S := by
    unfold S wtRad
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt | fun_prop
  have h : (contact,0) ∈ S := by
    norm_num [S,contact,Cost.d,wtRad]
  filter_upwards [op.mem_nhds h] with z hz
  obtain ⟨a,b,c,l,m,n,r⟩ := hz
  exact Cost.formula z.1 z.2 a b c l m n r

end
end Birrell.Decode
