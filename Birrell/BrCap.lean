module

public import Birrell.CurvBranch

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem balanced_fourth {f : ℝ → ℝ} {t : ℝ} (df : DifferentiableAt ℝ f t)
    (m : IsLocalMax f t) {a b : ℝ} (he : (1-t)*a+t*b=f t)
    (h : ∀ᶠ s in 𝓝 t, f s ≤ (1-s)*a+s*b) : b=a := by
  have q : IsLocalMin (fun s => (1-s)*a+s*b-f s) t := by
    filter_upwards [h] with s hs
    change (1-t)*a+t*b-f t ≤ _
    rw [he,sub_self]
    exact sub_nonneg.mpr hs
  have l := q.hasDerivAt_eq_zero ((((hasDerivAt_id' t).const_sub 1).mul_const a |>.add
    ((hasDerivAt_id' t).mul_const b)).sub df.hasDerivAt)
  linarith [m.deriv_eq_zero]

theorem balanced_all {ρ : Fin 4 → Mat}
    (hc : ∀ i, (J*ρ (cycle i)).trace = (J*ρ i).trace)
    (h : 1-(J*ρ 3).trace.re = paperCost J ρ) (i : Fin 4) :
    1-(J*ρ i).trace.re = paperCost J ρ := by
  have x : (J*ρ 1).trace = (J*ρ 0).trace := hc 0
  have y : (J*ρ 2).trace = (J*ρ 1).trace := hc 1
  simp only [paperCost,Fin.sum_univ_four,Matrix.mul_add,trace_add,Complex.add_re,y,x] at h ⊢
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,y,x] <;> linarith

def weightFor (v : Budget) (p : Triple) : ℝ :=
  match v with
  | .mean => 0
  | .cap => tauHat p

def costFor (v : Budget) (p : Triple) := wtCost p (weightFor v p)
def gram3 (p : Triple) := chart (replicate3 p)
def score3 (p : Triple) := rawScore (gram3 p)
def penalty3 (p : Triple) := cyclicLoss p.1 p.2.1

theorem weight_tends (v : Budget) : Tendsto (weightFor v) (𝓝 contact) (𝓝 0) := by
  cases v with
  | mean => exact tendsto_const_nhds
  | cap => exact wt_contact.2.2 ▸ (tauHat_cont wt_contact.1).tendsto

theorem gram3_cont : Continuous gram3 := chart_cont.comp (show Continuous replicate3 by
  unfold replicate3;fun_prop)

theorem wt_max {p : Triple} {t : ℝ} (g : 0 < wtRad p t)
    (mx : ∀ u, u ≠ t → wtCost p u < wtCost p t)
    {ρ : Fin 4 → Mat} (eq : charge J ρ t 3=wtCost p t)
    (h : ∀ᶠ s in 𝓝 t, wtCost p s ≤ charge J ρ s 3) :
    1-(J*ρ 3).trace.re = paperCost J ρ := by
  have df : DifferentiableAt ℝ (wtCost p) t := by
    have u : DifferentiableAt ℝ (wtRad p) t := by unfold wtRad;fun_prop
    exact ((differentiableAt_const (2:ℝ) |>.sub (((differentiableAt_id (x:=t)).const_sub 1).mul_const
      (wtK p))).sub (u.sqrt g.ne')).div_const 4
  have m : IsLocalMax (wtCost p) t := by
    filter_upwards with u
    rcases eq_or_ne u t with he|he
    · exact le_of_eq (congrArg _ he)
    · exact (mx u he).le
  simp only [charge_eq] at h eq
  exact balanced_fourth df m eq h

end
end Birrell.Decode
