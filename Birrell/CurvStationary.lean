module

public import Birrell.CurvLoss
public import Birrell.CurvRegion

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

def replicate3 (p : Triple) : Chart :=
  (fun _ => p.2.2, fun _ => p.1, fun _ => p.2.1)

def extract3 (x : Chart) : Triple := (x.2.1 0,x.2.2 0,x.1 0)

theorem cyclic_coordinates {x : Chart} (h : cyclic (chart x)) : replicate3 (extract3 x)=x := by
  have r : (x.1 1:ℂ) = x.1 0 := h 0 3
  have t : (x.1 2:ℂ) = x.1 1 := h 1 3
  have a : (x.2.1 1:ℂ)+x.2.2 1*Complex.I=(x.2.1 0:ℂ)+x.2.2 0*Complex.I := h 0 1
  have b : (x.2.1 2:ℂ)+x.2.2 2*Complex.I=(x.2.1 1:ℂ)+x.2.2 1*Complex.I := h 1 2
  have eq := And.intro (congrArg Complex.re a) (congrArg Complex.im a)
  have eq' := And.intro (congrArg Complex.re b) (congrArg Complex.im b)
  simp at r t eq eq'
  ext i <;> fin_cases i <;> simp [replicate3,extract3,eq.1,eq.2,eq'.1,eq'.2,r,t]

theorem valid_near : ∀ᶠ x in 𝓝 centerH, validModes (extract3 x) := by
  have f : Continuous (fun x : Chart => 1+2*(extract3 x).1) := by unfold extract3;fun_prop
  have g : Continuous (fun x : Chart => 1-(extract3 x).1-Real.sqrt 3*(extract3 x).2.1) := by
    unfold extract3;fun_prop
  have u : 0 < 1+2*(extract3 centerH).1 := by norm_num [extract3,centerH]
  have v : 0 < 1-(extract3 centerH).1-Real.sqrt 3*(extract3 centerH).2.1 := by
    simp only [extract3,centerH]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  filter_upwards [(f.tendsto _).eventually (Ioi_mem_nhds u),
    (g.tendsto _).eventually (Ioi_mem_nhds v)] with x hx hy
  exact ⟨le_of_lt hx,le_of_lt hy⟩

def objective3 (s τ γ : ℝ) (p : Triple) :=
  functional s τ (chart (replicate3 p)) + γ*cyclicLoss p.1 p.2.1

/-- The first variation vanishes in every cyclic direction. -/
def stationary3 (s τ γ : ℝ) (p : Triple) :=
  ∀ q : Triple, HasDerivAt (fun t : ℝ => objective3 s τ γ ((1-t) • p + t • q)) 0 0

theorem cyclic_min {r s τ γ : ℝ} (hg : 0 ≤ γ)
    (cf : ConcaveOn ℝ (patch r) (fun H => -functional s τ H))
    {p q : Triple} (hp : replicate3 p ∈ Metric.ball centerH r)
    (hq : replicate3 q ∈ Metric.ball centerH r)
    (vp : validModes p) (vq : validModes q) (stat : stationary3 s τ γ p) :
    objective3 s τ γ p ≤ objective3 s τ γ q := by
  let f := fun t : ℝ => objective3 s τ γ ((1-t) • p + t • q)
  have d : HasDerivAt f 0 0 := stat q
  have h0 : f 0=objective3 s τ γ p := by simp [f]
  suffices 0 ≤ objective3 s τ γ q-objective3 s τ γ p from sub_nonneg.mp this
  apply le_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  have ht' : 0 < t := ht
  have h : 0 ≤ 1-t := sub_nonneg.mpr (le_of_lt hu)
  have e : 1-t+t=1 := by ring
  rw [zero_add,h0,smul_eq_mul,inv_mul_le_iff₀ ht']
  have b := cf.2 (show chart (replicate3 p) ∈ patch r from ⟨_,hp,rfl⟩)
    (show chart (replicate3 q) ∈ patch r from ⟨_,hq,rfl⟩) h ht'.le e
  rw [← chart_affine _ _ e,smul_eq_mul,smul_eq_mul] at b
  have w : replicate3 ((1-t) • p + t • q) = (1-t) • replicate3 p + t • replicate3 q := rfl
  rw [← w] at b
  have l := mul_le_mul_of_nonneg_left (cyclic_mix vp vq h ht'.le e) hg
  change objective3 s τ γ ((1-t) • p + t • q) - _ ≤ _
  simp only [objective3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [b,l]

end
end Birrell.Decode
