module

public import Birrell.CurvSpectrum

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

/-- Full unit-diagonal Gram matrix with the three equal question weights
and a distinguished fourth label. The trace remains four. -/
def weightedH (τ : ℝ) (H : Mat) := scaled (wt τ 3) * H * scaled (wt τ 3)

def tailCost (H : Mat) := (4-traceNorm (H-1))/8

def priorGram (H : Mat) := (1/4:ℂ) • H

def rawScore (H : Mat) := 1/2 + (∑ j, beta (priorGram H) j)/6

def functional (s τ : ℝ) (H : Mat) := s*tailCost (weightedH τ H) - rawScore H
def onChart (p : ℝ × ℝ) (x : Chart) := functional p.1 p.2 (chart x)

theorem weighted_zero (H : Mat) : weightedH 0 H = H := by
  have z : scaled (wt 0 3)=1 := by simp [scaled,wt]
  rw [weightedH,z,Matrix.one_mul,Matrix.mul_one]

theorem four_spec {H : Mat} {V : unitary Mat} {u : Fin 4 → ℝ}
    (he : priorGram H=spectralMat V u) :
    H=spectralMat V (fun i => 4*u i) := by
  have w := spec_shift V u 4 0
  simpa [← he,priorGram,smul_smul] using w

theorem separated {s : Fin 4 → ℝ} {V : unitary Mat}
    (h : tube (spectralMat V s)) (hs : Antitone s) (ht : ∑ i,s i=4) :
    (∀ i, 0 < s i ∧ s i < 2) ∧ 1 < s 1 ∧ s 2 < 1 := by
  have g (i) := abs_lt.mp (spec_abs_lt h i)
  have l (i) : 0 < s i ∧ s i < 2 := by
    constructor <;> nlinarith [(g i).2]
  have z (i) : s i < 1/2 ∨ 3/2 < s i := by
    by_contra! f
    nlinarith [(g i).1,mul_nonneg (sub_nonneg.mpr f.1) (sub_nonneg.mpr f.2)]
  rw [Fin.sum_univ_four] at ht
  refine ⟨l,?_,?_⟩
  · rcases z 1 with h|h
    · linarith [(l 0).2,hs (show (1:Fin 4) ≤ 2 by decide),hs (show (1:Fin 4) ≤ 3 by decide)]
    · linarith
  · rcases z 2 with h|h
    · linarith
    · linarith [(l 3).1,hs (show (0:Fin 4) ≤ 2 by decide),hs (show (1:Fin 4) ≤ 2 by decide)]

theorem tail_formula {H : Mat} {V : unitary Mat} {s : Fin 4 → ℝ}
    (h : tube H) (he : priorGram H=spectralMat V s)
    (hs : Antitone s) (t : ∑ i,s i=1) :
    tailCost H=s 2+s 3 := by
  rw [four_spec he] at h ⊢
  obtain ⟨_,l,r⟩ := separated h (fun _ _ hi => mul_le_mul_of_nonneg_left (hs hi) (by norm_num))
    (by rw [← Finset.mul_sum,t,mul_one])
  rw [tailCost,spec_sub,spectral_traceNorm,Fin.sum_univ_four]
  rw [Fin.sum_univ_four] at t
  rw [abs_of_nonneg (by linarith [hs (show (0:Fin 4) ≤ 1 by decide)] : 0 ≤ 4*s 0-1),
    abs_of_nonneg (by linarith : 0 ≤ 4*s 1-1),
    abs_of_nonpos (by linarith : 4*s 2-1 ≤ 0),
    abs_of_nonpos (by linarith [hs (show (2:Fin 4) ≤ 3 by decide)] : 4*s 3-1 ≤ 0)]
  linarith

theorem Ordered.desc {q a b : ℝ} (ho : Ordered q a b) : Antitone (spec q a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [spec]
  all_goals linarith [ho.a0,ho.b0,ho.ab]

theorem tail_spec {q a b : ℝ} {H : Mat} {V : unitary Mat}
    (h : tube H) (ho : Ordered q a b)
    (he : priorGram H=spectralMat V (spec q a b)) : tailCost H=q := by
  rw [tail_formula h he ho.desc (spec_sum _ _ _)]
  simp [spec];ring

end
end Birrell.Decode
