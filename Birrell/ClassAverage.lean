module

public import Birrell.ExFrames

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {e : ℝ} {ρ : ∀ w, Fin 4 → M (d w) (d w)}
    {P : ∀ w, M (d w) (d w)} {O : ∀ w, Fin 3 → M (d w) (d w)}

def Game (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w))
    (O : ∀ w, Fin 3 → M (d w) (d w)) : Prop :=
  (∀ᵐ w ∂μ, (∀ i, Density (ρ w i)) ∧ IsStarProjection (P w) ∧
      (P w).rank = 2 ∧ ∀ j, BinaryObservable (O w j)) ∧
  (∀ j, Integrable (fun w => response (withPrior (ρ w)) (O w) j) μ) ∧
    Integrable (fun w => paperCost (P w) (ρ w)) μ

def Caps (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w)) (e : ℝ) : Prop :=
  ∀ᵐ w ∂μ, ∀ i, 1-(P w*ρ w i).trace.re ≤ e

def Allowed (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w)) (e : ℝ) : Prop :=
  (∫ w, paperCost (P w) (ρ w) ∂μ) ≤ e ∨ Caps μ ρ P e

def vector (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (O : ∀ w, Fin 3 → M (d w) (d w)) :=
  avg μ (fun w => response (withPrior (ρ w)) (O w))

theorem average_cost (g : Game μ ρ P O) (budget : Allowed μ ρ P e) :
    (∫ w, paperCost (P w) (ρ w) ∂μ) ≤ e := by
  have ic := g.2.2
  rcases budget with bd | bd
  · exact bd
  have ub : ∀ᵐ w ∂μ, paperCost (P w) (ρ w) ≤ e := by
    filter_upwards [bd] with w hw
    rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp [Fin.sum_univ_succ]
    linarith [hw 0,hw 1,hw 2,hw 3]
  simpa using integral_mono_ae ic (integrable_const e) ub

variable {v : Ω → Fin 3 → ℝ} {c : Ω → ℝ}

theorem tight_average {e : ℝ} (_lo : 0 ≤ e) (hi : e ≤ 1/2)
    (iv : ∀ j, Integrable (fun w => v w j) μ) (ic : Integrable c μ)
    (cost : (∫ w, c w ∂μ) ≤ e)
    (h : ∀ u, ∀ᵐ w ∂μ, 0 ≤ margin e u (v w) (c w)) :
    (∑ j, (avg μ v j)^2) = S e →
      ∀ᵐ w ∂μ, margin e (avg μ v) (v w) (c w)=0 := by
  have aux (u : Fin 3 → ℝ) :
      0 ≤ margin e u (avg μ v) e ∧ (margin e u (avg μ v) e = 0 →
        ∀ᵐ w ∂μ, margin e u (v w) (c w) = 0) := by
    have it (j) (_ : j ∈ Finset.univ) := (iv j).const_mul (u j)
    have ia : Integrable (fun w => S e + (∑ j, (u j)^2) - 2*(∑ j, u j*v w j)) μ := (integrable_const (S e + ∑ j, (u j)^2) (μ:=μ)).sub
      ((integrable_finsetSum _ it).const_mul 2)
    have ib : Integrable (fun w => 8*(1-2*e)*(c w-e)) μ := (ic.sub (integrable_const e)).const_mul (8*(1-2*e))
    have ig : Integrable (fun w => margin e u (v w) (c w)) μ := ia.add ib
    have r : (∫ w, margin e u (v w) (c w) ∂μ) = margin e u (avg μ v) (∫ w,c w ∂μ) := by
      unfold margin
      rw [integral_add ia ib,integral_sub (integrable_const _) ((integrable_finsetSum _ it).const_mul _),
        integral_const_mul,integral_finsetSum _ it,integral_const_mul,integral_sub ic (integrable_const _)]
      simp [avg,integral_const_mul]
    have hn := integral_nonneg_of_ae (h u)
    have up : (∫ w, margin e u (v w) (c w) ∂μ) ≤ margin e u (avg μ v) e := by
      rw [r]
      unfold margin
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    refine ⟨hn.trans up,fun hz => ?_⟩
    exact (integral_eq_zero_iff_of_nonneg_ae (h u) ig).mp (le_antisymm (up.trans hz.le) hn)

  intro he
  apply (aux (avg μ v)).2
  simp only [margin,← sq,sub_self,mul_zero,add_zero,he]
  ring

theorem tight_margin {u v : Fin 3 → ℝ} {c : ℝ} (hz : margin e u v c=0)
    (hn : 0 ≤ margin e v v c) : v = u := by
  have h : margin e v v c + (∑ j, (v j-u j)^2) = 0 := by
    rw [← hz]; simp only [margin,Fin.sum_univ_three]; ring
  funext j
  have z : ∑ j, (v j-u j)^2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp z j (Finset.mem_univ _)))

theorem seed_tight (lo : 0 ≤ e) (hi : e ≤ 1/2) (g : Game μ ρ P O) (bd : Allowed μ ρ P e)
    (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    ∀ᵐ w ∂μ, margin e (vector μ ρ O) (response (withPrior (ρ w)) (O w))
      (projectorCost (P w) (meanState (ρ w))) = 0 ∧
      response (withPrior (ρ w)) (O w) = vector μ ρ O := by
  have a := tight_average (v:=fun w => response (withPrior (ρ w)) (O w)) lo hi
    g.2.1 g.2.2 (average_cost g bd) (fun u => by
      filter_upwards [g.1] with w h
      rw [paper_cost_eq]
      exact (mixed_margin lo hi h.2.1 h.2.2.1.le h.2.2.2 h.1 u).1) he
  filter_upwards [a,g.1] with w z h
  rw [paper_cost_eq] at z
  exact ⟨z,tight_margin z (mixed_margin lo hi h.2.1 h.2.2.1.le h.2.2.2 h.1 _).1⟩

theorem vector_of_constant {u : Fin 3 → ℝ}
    (h : ∀ᵐ w ∂μ, response (withPrior (ρ w)) (O w)=u) : vector μ ρ O=u := by
  funext j
  have z : (fun w => response (withPrior (ρ w)) (O w) j) =ᵐ[μ] (fun _ => u j) :=
    h.mono fun _ a => congrFun a j
  rw [vector,avg,integral_congr_ae z]
  simp

end
end Birrell.Decode.Classify
