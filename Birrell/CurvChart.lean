module

public import Birrell.ExReduction

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
abbrev Chart := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)
def centerH : Chart := (fun _ => 1/2,fun _ => 0,fun _ => 1/2)
def chart (p : Chart) : M 4 4 :=
  !![1, (p.2.1 0:ℂ) + p.2.2 0 * Complex.I, (p.2.1 2:ℂ) - p.2.2 2 * Complex.I, p.1 0;
     (p.2.1 0:ℂ) - p.2.2 0 * Complex.I, 1, (p.2.1 1:ℂ) + p.2.2 1 * Complex.I, p.1 1;
     (p.2.1 2:ℂ) + p.2.2 2 * Complex.I, (p.2.1 1:ℂ) - p.2.2 1 * Complex.I, 1, p.1 2;
     p.1 0, p.1 1, p.1 2, 1]

theorem chart_herm (p : Chart) : (chart p).IsHermitian := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [chart,sub_eq_add_neg]

theorem chart_diag (p : Chart) (i) : chart p i i = 1 := by
  fin_cases i <;> rfl

theorem chart_center : chart centerH = contactGram := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [chart,centerH,contactGram,Matrix.one_apply]

end
end Birrell.Decode
