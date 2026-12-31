module

public import Birrell.CurvFunctional
public import Birrell.CurvSqrt

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem smooth_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Mat} {x : E} (h : ∀ i j, ContDiffAt ℝ 2 (fun y => f y i j) x) :
    ContDiffAt ℝ 2 f x := by
  have eq : f=fun y => ∑ i : Fin 4, ∑ j : Fin 4, f y i j • (Matrix.single i j (1:ℂ)) := by
    funext y
    ext a b : 2
    simp [Matrix.sum_apply,Matrix.single,ite_and]
  rw [eq]
  exact ContDiffAt.sum (fun i _ => ContDiffAt.sum fun j _ =>
    (h i j).smul contDiffAt_const)

theorem chart_smooth (p) : ContDiffAt ℝ 2 chart p := by
  apply smooth_entries
  intro i j
  have h (f : Chart → ℝ) (hf : ContDiffAt ℝ 2 f p) :
      ContDiffAt ℝ 2 (fun x => (f x:ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hf
  fin_cases i <;> fin_cases j <;> simp only [chart,of_apply] <;> simp <;> fun_prop

theorem chart_cont : Continuous chart := continuous_iff_continuousAt.mpr fun p =>
  (chart_smooth p).continuousAt

theorem prior_pos {H : Mat} (h : H.PosDef) : (priorGram H).PosDef := by
  exact h.smul (show (0:ℂ) < 1/4 by rw [Complex.lt_def];norm_num)

theorem smooth_score_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Mat} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hh : ∀ y, (f y).IsHermitian) (n : tube (f x)) :
    ContDiffAt ℝ 2 (fun y => rawScore (f y)) x := by
  have hp := prior_pos (tube_pos (hh _) n)
  have he : ∀ᶠ y in 𝓝 x, (priorGram (f y)).PosSemidef := by
    filter_upwards [hf.continuousAt.eventually (tube_open.mem_nhds n)] with y hy
    exact (prior_pos (tube_pos (hh y) hy)).posSemidef
  have h := sqrt_smooth (show ContDiffAt ℝ 2 (fun y => priorGram (f y)) x
    from (contDiffAt_const (c:=(1/4:ℂ))).smul hf) hp he
  let X := CFC.sqrt (priorGram (f x))
  have sq : X*X=priorGram (f x) := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have u : IsUnit X := isUnit_of_mul_isUnit_left (show IsUnit (X*X) from sq.symm ▸ hp.isUnit)
  have v (j) : ContDiffAt ℝ 2 (fun y => beta (priorGram (f y)) j) x := by
    let D := Matrix.diagonal fun i => (signD j i : ℂ)
    have d : D*D=1 := by
      rw [show D = Matrix.diagonal (fun i => (signD j i : ℂ)) from rfl,diagonal_mul_diagonal]
      have z : (fun i => (signD j i:ℂ)*(signD j i:ℂ)) = fun _ => (1:ℂ) := by
        funext i
        fin_cases j <;> fin_cases i <;> simp [signD]
      rw [z,diagonal_one]
    have b : IsUnit D := isUnit_of_mul_isUnit_left (show IsUnit (D*D) by rw [d];exact isUnit_one)
    have e : IsUnit (X*D*X).det := (Matrix.isUnit_iff_isUnit_det _).mp ((u.mul b).mul u)
    have norm := norm_smooth ((h.mul (contDiffAt_const (c:=D))).mul h) e
    exact norm.congr_of_eventuallyEq (he.mono fun y hy => beta_eq hy j)
  exact contDiffAt_const.add ((ContDiffAt.sum (fun i _ => v i)).div_const _)

theorem scaling_smooth : ContDiffAt ℝ 2 (fun τ => scaled (wt τ 3)) 0 := by
  apply smooth_entries
  intro i j
  by_cases e : i=j
  · subst j
    simp only [scaled,diagonal_apply_eq]
    have s : ContDiffAt ℝ 2 (fun τ => wt τ 3 i) 0 := by
      by_cases t : i=3 <;> simp only [wt,t,ite_true,ite_false] <;> fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (s.sqrt (by simp [wt]))
  · simp [scaled,e];exact contDiffAt_const

theorem centre_unit : IsUnit (contactGram-1).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply isUnit_of_mul_isUnit_left (y:=contactGram-1)
  rw [← pow_two,centre_id]
  exact ⟨⟨_,(4/3:ℂ) • (1:Mat),by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]; norm_num,
    by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul];norm_num⟩,rfl⟩

theorem chart_smooth_at (s : ℝ) :
    ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Chart => onChart z.1 z.2) ((s,0),centerH) := by
  let p := ((s,(0:ℝ)),centerH)
  have f : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Chart => chart z.2) p :=
    (chart_smooth _).comp p contDiffAt_snd
  have sc : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Chart => scaled (wt z.1.2 3)) p :=
    scaling_smooth.comp p (f:=fun z : (ℝ × ℝ) × Chart => z.1.2) (by fun_prop)
  have norm := norm_smooth (((sc.mul f).mul sc).sub (contDiffAt_const (c:=(1:Mat))))
    (show IsUnit (weightedH 0 (chart centerH)-1).det by rw [chart_center,weighted_zero];exact centre_unit)
  exact ((contDiffAt_fst.comp p contDiffAt_fst).mul
    ((contDiffAt_const.sub norm).div_const _)).sub
    (smooth_score_at f (fun _ => chart_herm _) (by change tube (chart centerH);rw [chart_center];exact centre_mem))

end
end Birrell.Decode
