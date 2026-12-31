module

public import Birrell.ExBase
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem partial_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : P → E → Y} {p : P} {x : E} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ (n+1) (fun z : P × E => f z.1 z.2) (p,x)) :
    ContDiffAt ℝ n (fun z : P × E => fderiv ℝ (f z.1) z.2) (p,x) := by
  let g : (P × E) → E → Y := fun z => f z.1
  have u : ContDiffAt ℝ (n+1) (Function.uncurry g) ((p,x),x) := by
    exact h.comp ((p,x),x) (f := fun a : (P × E) × E => (a.1.1,a.2)) (by fun_prop)
  exact u.fderiv_succ contDiffAt_snd

theorem hessian_continuous {f : P → E → ℝ} {p : P} {x : E}
    (h : ContDiffAt ℝ 2 (fun z : P × E => f z.1 z.2) (p,x)) :
    ContinuousAt (fun z : P × E => fderiv ℝ (fderiv ℝ (f z.1)) z.2) (p,x) := by
  have u := partial_smooth (f := f) (n:=1) h
  have w := partial_smooth (f := fun p => fderiv ℝ (f p)) (n:=0) (p:=p) (x:=x) (by simpa using u)
  exact w.continuousAt

theorem hessian_line {g : E → ℝ} (x v : E) {t : ℝ}
    (h : ContDiffAt ℝ 2 g (x + t • v)) :
    HasDerivAt (fun s : ℝ => g (x + s • v)) (fderiv ℝ g (x+t • v) v) t ∧
    HasDerivAt (deriv (fun s : ℝ => g (x+s • v)))
      (fderiv ℝ (fderiv ℝ g) (x+t • v) v v) t := by
  let L := fun s : ℝ => x+s • v
  have line (s) : HasDerivAt L v s := by
    simpa only [L,one_smul] using (((hasDerivAt_id' s).smul_const v).const_add x)
  have d (s) (hs : ContDiffAt ℝ 2 g (L s)) :
      HasDerivAt (fun s => g (L s)) (fderiv ℝ g (L s) v) s :=
    (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (line s)
  refine ⟨d t h,?_⟩
  have hg : ContDiffAt ℝ 1 (fderiv ℝ g) (L t) := h.fderiv_right (by norm_num)
  have step := (hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line t)
  have z : HasDerivAt (fun s => fderiv ℝ g (L s) v) (fderiv ℝ (fderiv ℝ g) (L t) v v) t := by
    simpa [Function.comp_def] using step.clm_apply (hasDerivAt_const t v)
  refine z.congr_of_eventuallyEq ?_
  have c : Tendsto L (𝓝 t) (𝓝 (x+t • v)) := (line t).continuousAt
  filter_upwards [c.eventually (h.eventually (by norm_num))] with s hs
  exact (d s hs).deriv

theorem hessian_perturb {f : P → E → ℝ} {p0 : P} {x0 : E} {k : ℝ}
    (h : ContDiffAt ℝ 2 (fun z : P × E => f z.1 z.2) (p0,x0)) (hk : 0<k)
    (pos : ∀ v : E, 2*k*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (f p0)) x0 v v) :
    ∀ᶠ z : P × E in 𝓝 (p0,x0), ContDiffAt ℝ 2 (f z.1) z.2 ∧
      ∀ v : E, k*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (f z.1)) z.2 v v := by
  let H := fun z : P × E => fderiv ℝ (fderiv ℝ (f z.1)) z.2
  have c : ContinuousAt H (p0,x0) := hessian_continuous (f:=f) h
  have v0 : ContinuousAt (fun z => ‖H z - H (p0,x0)‖) (p0,x0) :=
    ContinuousAt.norm (f := fun z => H z - H (p0,x0)) (c.sub continuousAt_const)
  have k0 : ‖H (p0,x0) - H (p0,x0)‖ < k := by rw [sub_self,ContinuousLinearMap.opNorm_zero];exact hk
  filter_upwards [v0.eventually (gt_mem_nhds k0), h.eventually (by norm_num)] with z hz hs
  refine ⟨hs.comp z.2 (f:=fun x => (z.1,x)) (by fun_prop), fun v => ?_⟩
  let D := H z - H (p0,x0)
  have n : ‖D‖ ≤ k := le_of_lt hz
  have b : ‖D v v‖ ≤ k*‖v‖^2 := by
    refine (D v).le_opNorm v |>.trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right n
      (norm_nonneg _))) (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_le] at b
  have lo : -(k*‖v‖^2) ≤ fderiv ℝ (fderiv ℝ (f z.1)) z.2 v v -
      fderiv ℝ (fderiv ℝ (f p0)) x0 v v := b.1
  linarith [pos v]

theorem line_quadratic {g : E → ℝ} {x : E} {v : E} {b : ℝ} {t : ℝ}
    (h : ContDiffAt ℝ 2 g (x+t • v)) :
    let u := fun s : ℝ => g (x+s • v) - b*s^2
    ContinuousAt u t ∧ deriv (deriv u) t = fderiv ℝ (fderiv ℝ g) (x+t • v) v v - 2*b := by
  let F := fun s : ℝ => g (x+s • v)
  have d (s : ℝ) : HasDerivAt (fun r => b*r^2) (2*b*s) s := by
    convert ((hasDerivAt_id' s).pow 2).const_mul b using 1
    norm_num; ring
  have eq : deriv (fun s : ℝ => g (x+s • v) - b*s^2) =ᶠ[𝓝 t]
      (fun s => deriv F s - 2*b*s) := by
    have c : Tendsto (fun s : ℝ => x+s • v) (𝓝 t) (𝓝 (x+t • v)) := by
      exact (show Continuous (fun s : ℝ => x+s • v) by fun_prop).continuousAt
    filter_upwards [c.eventually (h.eventually (by norm_num))] with s hs
    have r := (hessian_line x v hs).1
    exact ((r.sub (d s)).deriv.trans (by rw [show deriv F s = _ from r.deriv]))
  obtain ⟨h₁,h₂⟩ := hessian_line x v h
  refine ⟨(h₁.sub (d t)).continuousAt,?_⟩
  have h₃ : HasDerivAt (fun s : ℝ => 2*b*s) (2*b) t := by
    simpa using (hasDerivAt_id' t).const_mul (2*b)
  exact ((h₂.sub h₃).congr_of_eventuallyEq eq).deriv

theorem curvature_line_below {g : E → ℝ} {x : E} {v : E} {k : ℝ}
    (h : ContDiffAt ℝ 2 g x) (hg : ∀ᶠ y in 𝓝 x, k*‖y-x‖^2 ≤ g y - g x)
    (lt : fderiv ℝ (fderiv ℝ g) x v v < 2*k*‖v‖^2) :
    let u := fun s : ℝ => g (x+s • v) - k*‖v‖^2*s^2
    ∀ᶠ t : ℝ in 𝓝 0, ContinuousAt u t ∧ deriv (deriv u) t < 0 ∧ u 0 ≤ u t := by
  have a : ContDiffAt ℝ 1 (fderiv ℝ g) x := h.fderiv_right (by norm_num)
  have b : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ g)) x := a.fderiv_right (by norm_num)
  have q : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ g) y v v) x := by
    exact ((b.clm_apply contDiffAt_const).clm_apply contDiffAt_const).continuousAt
  have c : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • v) by fun_prop).tendsto 0
  dsimp only
  filter_upwards [c.eventually (h.eventually (by norm_num)),c.eventually hg,
    c.eventually (q.eventually (gt_mem_nhds lt))] with t ht h₁ h₂
  obtain ⟨r,d⟩ := line_quadratic (b:=k*‖v‖^2) (x:=x) (v:=v) (t:=t) ht
  refine ⟨r,by rw [d];linarith,?_⟩
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h₁
  simp only [zero_smul,add_zero]
  linarith

theorem hessian_growth {g : E → ℝ} {x : E} {k : ℝ}
    (h : ContDiffAt ℝ 2 g x) (hg : ∀ᶠ y in 𝓝 x, k*‖y-x‖^2 ≤ g y - g x)
    (v : E) : 2*k*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ g) x v v := by
  by_contra! lt
  let u := fun s : ℝ => g (x+s • v) - k*‖v‖^2*s^2
  obtain ⟨δ,d0,r⟩ := Metric.mem_nhds_iff.mp (curvature_line_below h hg lt)
  have a : StrictConcaveOn ℝ (Metric.ball 0 δ) u :=
    strictConcaveOn_of_deriv2_neg' (convex_ball _ _) (fun _ ht => (r ht).1.continuousWithinAt)
      fun _ ht => (r ht).2.1
  have l : -δ/2 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt];constructor <;> linarith
  have w : δ/2 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt];constructor <;> linarith
  have b := a.2 l w (by linarith) (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,show (1/2:ℝ)*(-δ/2)+1/2*(δ/2)=0 by ring] at b
  have l1 : u 0 ≤ u (-δ/2) := (r l).2.2
  have l2 : u 0 ≤ u (δ/2) := (r w).2.2
  linarith

theorem convex_of_hessian {U : Set E} {g : E → ℝ} (cu : Convex ℝ U)
    (h : ∀ x ∈ U, ContDiffAt ℝ 2 g x)
    (pos : ∀ x ∈ U, ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ g) x v v) : ConvexOn ℝ U g := by
  refine ⟨cu,?_⟩
  intro x hx y hy a b ha hb hab
  let L := fun s : ℝ => x+s • (y-x)
  have inside (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : L s ∈ U := by
    rw [show L s=(1-s) • x + s • y by unfold L;module]
    exact cu hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let u := fun s : ℝ => g (L s)
  have d (s) (hs : s ∈ Set.Icc (0:ℝ) 1) := hessian_line x (y-x) (t:=s) (h _ (inside s hs))
  have k : ConvexOn ℝ (Set.Icc (0:ℝ) 1) u :=
    convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun s hs => (d s hs).1.differentiableAt.differentiableWithinAt)
      (fun s hs => (d s hs).2.differentiableAt.differentiableWithinAt) (by
        intro s hs
        change 0 ≤ deriv (deriv u) s
        rw [show deriv (deriv u) s = _ from (d s hs).2.deriv]
        exact pos _ (inside s hs) _)
  have j := k.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  have q : L b = a • x + b • y := by
    rw [show a=1-b by linarith];unfold L;module
  simpa only [u,smul_eq_mul,mul_zero,mul_one,zero_add,q,show L 0 = x by simp [L],
    show L 1=y by simp [L]] using j

theorem uniform_curvature {f : P → E → ℝ} {p0 : P} {x0 : E} {k : ℝ}
    (h : ContDiffAt ℝ 2 (fun z : P × E => f z.1 z.2) (p0,x0)) (hk : 0 < k)
    (g : ∀ᶠ x in 𝓝 x0, k*‖x-x0‖^2 ≤ f p0 x - f p0 x0) :
    ∃ μ ε : ℝ, 0<μ ∧ 0<ε ∧ ∀ᶠ p in 𝓝 p0,
      (∀ x ∈ Metric.ball x0 ε, ∀ v, μ*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (f p)) x v v) ∧
      ConvexOn ℝ (Metric.ball x0 ε) (f p) := by
  have a : ContDiffAt ℝ 2 (f p0) x0 :=
    h.comp x0 (f:=fun x => (p0,x)) (by fun_prop)
  have e := hessian_perturb (f:=f) h hk (hessian_growth a g)
  obtain ⟨δ,d0,sub⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨k,δ,hk,d0,?_⟩
  filter_upwards [Metric.ball_mem_nhds p0 d0] with p hp
  have q (x) (hx : x ∈ Metric.ball x0 δ) : (p,x) ∈ Metric.ball (p0,x0) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hp,hx⟩
  refine ⟨fun x hx => (sub (q x hx)).2,?_⟩
  exact convex_of_hessian (convex_ball _ _) (fun x hx => (sub (q x hx)).1)
    fun x hx v => (mul_nonneg hk.le (sq_nonneg ‖v‖)).trans ((sub (q x hx)).2 v)

end
end Birrell.Decode
