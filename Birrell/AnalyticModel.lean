module

public import Birrell.AnalyticJet
public import Birrell.AnalyticChart
public import Birrell.CubicError

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section


theorem hasModel (v : Budget) : Nonempty (Model v) := by
  obtain ⟨T,hT⟩ := localCoords_regular v
  have inv := analytic_inverse (coords_analytic v) hT
  rw [coords_contact] at inv
  obtain ⟨U,a,r,l⟩ := inv
  have c := l.self_of_nhds
  rw [coords_contact] at c
  have t := a.continuousAt.tendsto
  rw [c] at t
  let d := fun (x y : ℝ) (z : Triple) => deficitForm v (U z) x y
  have an (x y : ℝ) : AnalyticAt ℝ (d x y) 0 := by
    have h := form_analytic v x y
    rw [← c] at h
    exact h.comp a
  have b (x y : ℝ) : d x y 0 = curvature v * (x + shift v*y)^2 + alpha v*y^2 := by
    rw [show d x y 0 = deficitForm v (U 0) x y by rfl,c,deficit_contact,form_split]
  let f := fun z => amplitude (U z).1 (U z).2.1
  have af : AnalyticAt ℝ f 0 := by
    have h := amp_analytic
    rw [← c] at h
    exact h.comp a
  let B : L := (3:ℝ) • (kappa • Z + Y)
  obtain ⟨K,hK,e⟩ := amplitude_change_budget v
  obtain ⟨A,hA,j,_⟩ := invert_coords v
  have bd : ∀ᶠ z : Triple in 𝓝 0, |f z - B z| ≤ (K*A^2)*‖z‖^2 := by
    filter_upwards [r,t.eventually e,t.eventually j] with z h u q
    change |f z - 3*(kappa*(localCoords v (U z)).2.2+(localCoords v (U z)).2.1)| ≤ _ at u
    rw [h] at u q
    refine u.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) q 2) hK.le).trans ?_)
    rw [mul_pow,mul_assoc]
  have f0 : f 0 = 0 := by
    have n := bd.self_of_nhds
    simpa using n
  have df : HasFDerivAt f B 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have p : 0 < K*A^2 := by positivity
    filter_upwards [bd,Metric.ball_mem_nhds (0:Triple) (div_pos hε p)] with z u h
    rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ p] at h
    rw [zero_add,f0,sub_zero,Real.norm_eq_abs]
    exact u.trans (by nlinarith only [mul_le_mul_of_nonneg_right h.le (norm_nonneg z)])
  refine ⟨⟨U,a,c,r,l,d 1 0,d 0 1,fun z => d 1 1 z - d 1 0 z - d 0 1 z,
    an 1 0, an 0 1,((an 1 1).sub (an 1 0)).sub (an 0 1),
    by rw [b];ring,by rw [b];ring,by simp only [b];ring,?_,f,af,fun _ => rfl,f0,df⟩⟩
  filter_upwards [r,t.eventually deficit_exact] with z h eq
  have hr : R (critical-z.2.2) - score3 (U z) = deficitForm v (U z) z.1 z.2.1 := by
    have w := eq v
    have hx := congrArg Prod.fst h
    change (U z).1 = z.1 at hx
    have hy : off3 (U z) = z.2.1 := congrArg (fun x : Triple => x.2.1) h
    have hu : critical-costFor v (U z) = z.2.2 := congrArg (fun x : Triple => x.2.2) h
    rw [hx,hy,show costFor v (U z) = critical-z.2.2 by linarith only [hu]] at w
    exact w
  rw [hr,form_polar v (U z) z.1 z.2.1]
  simp only [piece,d,show X z=z.1 by rfl,show Y z=z.2.1 by rfl]
  ring

end
end Birrell.Decode.LemmaFive
