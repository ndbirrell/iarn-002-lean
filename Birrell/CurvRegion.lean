module

public import Birrell.CurvPatch
public import Birrell.CurvRotate

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem support_region :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ p in 𝓝 contactPair, 0 ≤ p.1 ∧ -1/3 < p.2 ∧ p.2 < 1 ∧
      ConcaveOn ℝ (patch r) (fun H => -functional p.1 p.2 H) ∧
      ∀ H ∈ patch r, (∀ i, H i i=1) ∧ H.PosDef ∧ tube (weightedH p.2 H) := by
  let t := (contactPair,centerH)
  have a : ContinuousAt (fun z : (ℝ × ℝ) × Chart => chart z.2) t :=
    chart_cont.continuousAt.comp continuousAt_snd
  have b : ContinuousAt (fun z : (ℝ × ℝ) × Chart => scaled (wt z.1.2 3)) t :=
    (show ContinuousAt (fun τ => scaled (wt τ 3)) t.1.2 from
      scaling_smooth.continuousAt).comp (f := fun z : (ℝ × ℝ) × Chart => z.1.2)
        (by fun_prop)
  have c : ContinuousAt (fun z : (ℝ × ℝ) × Chart => weightedH z.1.2 (chart z.2)) t :=
    (b.mul a).mul b
  have u : tube (chart centerH) := by rw [chart_center]; exact centre_mem
  have w : tube (weightedH 0 (chart centerH)) := by rw [weighted_zero];exact u
  have e : ∀ᶠ z in 𝓝 t, tube (chart z.2) ∧ tube (weightedH z.1.2 (chart z.2)) :=
    (a.eventually (tube_open.mem_nhds u)).and (c.eventually (tube_open.mem_nhds w))
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp e
  obtain ⟨μ,ε,_,he,k⟩ := local_curvature
  have lt : 0 < contactPair.1 := by
    change 0 < tangentSlope critical
    have s : 0 < 1-2*critical := by linarith [critical_range.2]
    have q := C_pos critical_range.1.le critical_range.2.le
    unfold tangentSlope
    positivity
  refine ⟨min ε d,lt_min he hd,?_⟩
  filter_upwards [Metric.ball_mem_nhds contactPair hd,k,
    (continuous_fst.tendsto contactPair).eventually (Ioi_mem_nhds lt),
    (continuous_snd.tendsto contactPair).eventually
      (Ioo_mem_nhds (show -1/3 < contactPair.2 by change (-1:ℝ)/3 < 0;norm_num)
        (show contactPair.2 < 1 by exact zero_lt_one))] with p hp hk hs hb
  refine ⟨le_of_lt hs,hb.1,hb.2,patch_concave
    (hk.2.subset (Metric.ball_subset_ball (min_le_left _ _)) (convex_ball _ _)),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have g : (p,x) ∈ Metric.ball t d := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hp,Metric.ball_subset_ball (min_le_right _ _) hx⟩
  exact ⟨chart_diag x,tube_pos (chart_herm x) (h g).1,(h g).2⟩

end
end Birrell.Decode
