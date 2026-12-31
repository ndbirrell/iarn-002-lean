module

public import Birrell.CurvLocal
public import Birrell.CurvGauge
public import Birrell.CurvPerm

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

def patch (r : ℝ) := chart '' Metric.ball centerH r

def spin (x : Chart) : Chart :=
  (fun i => x.1 (i+1), fun i => x.2.1 (i+1), fun i => x.2.2 (i+1))

theorem chart_spin (x : Chart) : chart (spin x) = rot (chart x) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> rfl

theorem rot_patch {r : ℝ} : ∀ H ∈ patch r, rot H ∈ patch r := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨spin x,?_,chart_spin x⟩
  rw [Metric.mem_ball,dist_eq_norm] at hx ⊢
  apply lt_of_le_of_lt _ hx
  rw [Prod.norm_def,Prod.norm_def (spin x-centerH).2]
  have a : ‖(x-centerH).2‖ ≤ ‖x-centerH‖ := norm_snd_le _
  refine max_le ?_ (max_le ?_ ?_)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (norm_le_pi_norm (x-centerH).1 (i+1)).trans (norm_fst_le _)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (norm_le_pi_norm (x-centerH).2.1 (i+1)).trans ((norm_fst_le _).trans a)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (norm_le_pi_norm (x-centerH).2.2 (i+1)).trans ((norm_snd_le _).trans a)

theorem chart_affine (x y : Chart) {a b : ℝ} (h : a+b=1) :
    chart (a • x + b • y) = a • chart x + b • chart y := by
  have eq : (a:ℂ)+b=1 := by exact_mod_cast h
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [chart,Complex.real_smul,eq]
  all_goals ring

theorem patch_concave {p : ℝ × ℝ} {r : ℝ}
    (h : ConvexOn ℝ (Metric.ball centerH r) (onChart p)) :
    ConcaveOn ℝ (patch r) (fun H => -functional p.1 p.2 H) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb h
    exact ⟨_,(convex_ball centerH r) hx hy ha hb h,chart_affine x y h⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    rw [← chart_affine x y hab,smul_neg,smul_neg,← neg_add,neg_le_neg_iff]
    exact h.2 hx hy ha hb hab

end
end Birrell.Decode
