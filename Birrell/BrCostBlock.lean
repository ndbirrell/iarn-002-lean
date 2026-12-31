module

public import Birrell.BrCostModes

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4
namespace Cost
set_option maxHeartbeats 2800000

def plane (a b : ℝ) : Mat :=
  !![1,0,0,0;0,1,0,0;0,0,a,-b;0,0,b,a]

theorem plane_unitary {a b : ℝ} (h : a^2+b^2=1) : plane a b ∈ unitary Mat := by
  have g : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  apply Matrix.mem_unitaryGroup_iff.mpr
  change plane a b * (plane a b)ᴴ = 1
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,plane]
  all_goals first | ring1 | linear_combination g

theorem plane_exists {z w t : ℝ} (hw : 0 < w) (ht : t^2 = z^2+w^2) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ z*a+w*b=t*a ∧ w*a-z*b=t*b := by
  let s := Real.sqrt (w^2+(t-z)^2)
  have hp : 0 < s := by unfold s; positivity
  have hs : s^2=w^2+(t-z)^2 := Real.sq_sqrt (by positivity)
  refine ⟨w/s,(t-z)/s,?_,?_,?_⟩
  · field_simp;linarith
  · field_simp;ring
  · field_simp; nlinarith

def levels (l m c t : ℝ) : Fin 4 → ℝ := ![l,m,c+t,c-t]

theorem plane_diag {z w t a b : ℝ} (ha : z*a+w*b=t*a) (hb : w*a-z*b=t*b)
    (l m c : ℝ) :
    block l m (c+z) (c-z) w * plane a b =
     plane a b * Matrix.diagonal (fun i => (levels l m c t i:ℂ)) := by
  have f : (z:ℂ)*a+w*b=t*a := by exact_mod_cast ha
  have g : (w:ℂ)*a-z*b=t*b := by exact_mod_cast hb
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,block,plane,levels]
  all_goals first | linear_combination f | linear_combination g | linear_combination -f


theorem spectral {u X Y R v c z t : ℝ}
    (hu : u+2*X=c+z) (hv : v=c-z) (hR : 0<d*R)
    (ht : t^2=z^2+(d*R)^2) :
    ∃ V : unitary Mat, cyclicMat u X Y R v =
      spectralMat V (levels (u-X+d*Y) (u-X-d*Y) c t) := by
  obtain ⟨a,b,e,f,g⟩ := plane_exists hR ht
  let V : unitary Mat := ⟨base,base_unitary⟩ * ⟨_,plane_unitary e⟩
  let r := levels (u-X+d*Y) (u-X-d*Y) c t
  have h : cyclicMat u X Y R v * (V:Mat) = (V:Mat) * Matrix.diagonal (fun i => (r i:ℂ)) := by
    change cyclicMat u X Y R v * (base * plane a b) = (base * plane a b) * _
    rw [← Matrix.mul_assoc,transform,Matrix.mul_assoc,hu,hv,plane_diag f g,← Matrix.mul_assoc]
  refine ⟨V,?_⟩
  have w : (V:Mat)*(V:Mat)ᴴ=1 := V.property.2
  change cyclicMat u X Y R v = (V:Mat) * Matrix.diagonal (fun i => (r i:ℂ)) * _
  rw [← h,Matrix.mul_assoc,w,Matrix.mul_one]

theorem trace_norm {u X Y R v c z t : ℝ}
    (hu : u+2*X=c+z) (hv : v=c-z) (hR : 0<d*R)
    (ht : t^2=z^2+(d*R)^2)
    (hl : 0 ≤ u-X+d*Y) (hm : u-X-d*Y ≤ 0)
    (hp : 0 ≤ c+t) (hn : c-t ≤ 0) :
    traceNorm (cyclicMat u X Y R v) = 2*(d*Y+t) := by
  obtain ⟨V,h⟩ := spectral hu hv hR ht
  rw [h,spectral_traceNorm,Fin.sum_univ_four]
  change |u-X+d*Y|+|u-X-d*Y|+|c+t|+|c-t| = _
  rw [abs_of_nonneg hl,abs_of_nonpos hm,abs_of_nonneg hp,abs_of_nonpos hn]
  ring

end Cost
end
end Birrell.Decode
