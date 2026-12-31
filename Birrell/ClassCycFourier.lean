module

public import Birrell.ClassCycLower
public import Birrell.BrCostModes
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Col" => Matrix ι (Fin 3) ℂ
local notation "Mat" => Matrix ι ι ℂ
local notation "Sq" => M 3 3
set_option maxHeartbeats 1800000

open Cost (d dsq')

private def fourier : Sq :=
  !![(d:ℂ)/3,d/3,d/3;
    -d/6-Complex.I/2,-d/6+Complex.I/2,d/3;
    -d/6+Complex.I/2,-d/6-Complex.I/2,d/3]

private theorem fourier_unitary : fourier ∈ unitary Sq := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change fourier * fourierᴴ=1
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,fourier,map_ofNat]
  all_goals ring_nf
  all_goals simp only [dsq',Complex.I_sq]
  all_goals ring

private theorem fourier_flat (i j : Fin 3) : fourier i j * star (fourier i j) = 1/3 := by
  fin_cases i <;> fin_cases j <;> simp [fourier]
  all_goals ring_nf
  all_goals simp only [dsq',Complex.I_sq]
  all_goals ring

private def circulant (x y : ℝ) : Sq :=
  !![1,(x:ℂ)+y*Complex.I,(x:ℂ)-y*Complex.I;
    (x:ℂ)-y*Complex.I,1,(x:ℂ)+y*Complex.I;
    (x:ℂ)+y*Complex.I,(x:ℂ)-y*Complex.I,1]

private def levels (x y : ℝ) : Fin 3 → ℝ := ![1-x+d*y,1-x-d*y,1+2*x]

private theorem transform3 (x y : ℝ) :
    circulant x y * fourier = fourier * Matrix.diagonal (fun i => (levels x y i:ℂ)) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,fourier,circulant,levels,Matrix.diagonal_apply]
  all_goals ring_nf
  all_goals simp only [dsq',Complex.I_sq]
  all_goals ring

private theorem entries {G : Sq} (hh : G.IsHermitian)
    (hd : ∀ i, G i i = 1) (rot : ∀ i j : Fin 3, G (i+1) (j+1)=G i j) :
    G = circulant (G 0 1).re (G 0 1).im := by
  have z : (G 0 1).re + (G 0 1).im * Complex.I=G 0 1 := Complex.re_add_im _
  have w : ((G 0 1).re:ℂ) - (G 0 1).im * Complex.I = G 1 0 := by
    have p : star (G 0 1) = G 1 0 := by
      change Gᴴ 1 0 = _
      rw [hh.eq]
    rw [← p]
    apply Complex.ext <;> simp
  have a : G 1 2=G 0 1 := rot 0 1
  have b : G 2 0=G 0 1 := (rot 1 2).trans a
  have c : G 2 1=G 1 0 := rot 1 0
  have e : G 0 2=G 1 0 := (rot 2 1).trans c
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [circulant,hd,a,b,c,e,z,w]

omit [DecidableEq ι] in
/-- The three Fourier modes in descending order. Ties are permitted. -/
theorem flat_circulant (X : Col)
    (hd : ∀ i, (Xᴴ*X) i i = 1)
    (rot : ∀ i j : Fin 3, (Xᴴ*X) (i+1) (j+1) = (Xᴴ*X) i j) :
    ∃ (F : Sq) (s : Fin 3 → ℝ), Antitone s ∧ FlatBasis X F s := by
  let x := ((Xᴴ*X) 0 1).re
  let y := ((Xᴴ*X) 0 1).im
  have g : Xᴴ*X = circulant x y :=
    entries (posSemidef_conjTranspose_mul_self X).isHermitian hd rot
  let σ := Tuple.sortDesc (levels x y)
  let s := levels x y ∘ σ
  let F := Matrix.of fun i j => fourier i (σ j)
  have u : F ∈ unitary Sq := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change F*Fᴴ=1
    rw [← show fourier * fourierᴴ=1 from fourier_unitary.2]
    ext i j : 2
    simp only [F,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply]
    exact Equiv.sum_comp σ (fun k => fourier i k * star (fourier j k))
  have t : Xᴴ*X*F = F * Matrix.diagonal (fun i => (s i:ℂ)) := by
    rw [g]
    ext i j : 2
    rw [Matrix.mul_diagonal]
    have r := congrArg (fun Z : Sq => Z i (σ j)) (transform3 x y)
    rw [Matrix.mul_diagonal] at r
    simpa only [F,Matrix.of_apply,Matrix.mul_apply,s,Function.comp_apply] using r
  refine ⟨F,s,Tuple.antitone_sortDesc _,u,fun i j => fourier_flat i (σ j),?_⟩
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Fᴴ,
    Matrix.mul_assoc,t,← Matrix.mul_assoc,show Fᴴ*F=1 from u.1,Matrix.one_mul]

end
end Birrell.Decode.Classify

