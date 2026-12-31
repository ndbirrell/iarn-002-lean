module

public import Birrell.BrChoice

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix Cost
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Mat" => M 4 4
set_option maxHeartbeats 3000000

/-- Rows 0 and 1 are in the qubit plane. Rows 2 and 3 are exterior. -/
private def modes (a b s t u v : ℝ) : Mat :=
  !![a,0,0,0;0,0,s,u;0,b,0,0;0,0,t,v]

private def prepared (a b s t u v : ℝ) : Mat :=
  (1/2 : ℂ) • (modes a b s t u v * baseᴴ)

variable {a b B V U s t u v : ℝ}

private theorem modes_product (a b s t u v : ℝ) :
    (modes a b s t u v)ᴴ * modes a b s t u v =
      block (a^2) (b^2) (s^2+t^2) (u^2+v^2) (s*u+t*v) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [modes,block,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

private theorem prepared_gram (ha : a^2=3-B-V) (hb : b^2=V)
    (hB : s^2+t^2=B) (h1 : u^2+v^2=1) (hU : s*u+t*v=U) :
    fullGram (prepared a b s t u v) =
      gram3 ((B-1)/2,(3-B-2*V)/(2*Real.sqrt 3),U/Real.sqrt 3) := by
  let x := (B-1)/2
  let y := (3-B-2*V)/(2*d)
  let r := U/d
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)).ne'
  have hd1 : 1-x+d*y = 3-B-V := by unfold x y; field_simp; ring
  have hd2 : 1-x-d*y = V := by unfold x y; field_simp; ring
  have hx : 1+2*x=B := by unfold x; ring
  have hr : d*r=U := mul_div_cancel₀ U hd
  have e := transform 1 x y r 1
  rw [hd1,hd2,hx,hr] at e
  have z : base * baseᴴ = 1 := base_unitary.2
  have g : gram3 (x,y,r) = cyclicMat 1 x y r 1 := by
    simp [gram3,chart,replicate3,cyclicMat]
  change _ = gram3 (x,y,r)
  rw [g,fullGram,prepared,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
  norm_num
  rw [← Matrix.mul_assoc, Matrix.mul_assoc base, modes_product,ha,hb,hB,h1,hU,← e,
    Matrix.mul_assoc,z,Matrix.mul_one]

private theorem letter_trace (W : Mat) (i : Fin 4) :
    (J*letters4 W i).trace.re = 4 * ((W 0 i).re^2+(W 0 i).im^2+
                                      (W 1 i).re^2+(W 1 i).im^2) := by
  simp [J,letters4,colOuter,Matrix.trace,Fin.sum_univ_four,diagonal_mul,Complex.mul_re]
  ring

private theorem selected (a b s t u v : ℝ) (i : Fin 4) (hi : i ≠ 3) :
    (J*letters4 (prepared a b s t u v) i).trace.re = (a^2+s^2)/3 := by
  rw [letter_trace]
  simp only [prepared, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.conjTranspose_apply]
  fin_cases i <;> first | contradiction |
    simp [modes,base,Complex.mul_re,
      Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  all_goals ring_nf
  all_goals simp only [dsq]
  all_goals ring

private theorem omitted (a b s t u v : ℝ) :
    (J*letters4 (prepared a b s t u v) 3).trace.re = u^2 := by
  rw [letter_trace]
  simp only [prepared, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.conjTranspose_apply]
  simp [modes,base,Complex.mul_re,Complex.mul_im]
  ring

/-- Realize the prescribed cyclic Fourier data in a fixed qubit plane.
The three selected letters have equal exterior populations, even if the
fourth has a different exterior population. -/
theorem fourier_plane (hA : 0 ≤ 3-B-V) (hV : 0 ≤ V)
    (hB : s^2+t^2=B) (h1 : u^2+v^2=1) (hU : s*u+t*v=U) :
    ∃ W : M 4 4, WeightedFour W ∧
      fullGram W = gram3 ((B-1)/2,(3-B-2*V)/(2*Real.sqrt 3),U/Real.sqrt 3) ∧
      paperCost J (letters4 W) = (V+t^2+v^2)/4 ∧
      (∀ i : Fin 4, i ≠ 3 → 1-(J * letters4 W i).trace.re = (V+t^2)/3) ∧
      1-(J * letters4 W 3).trace.re = v^2 := by
  let a := Real.sqrt (3-B-V)
  let b := Real.sqrt V
  let W := prepared a b s t u v
  have ha : a^2 = 3-B-V := Real.sq_sqrt hA
  have hb : b^2 = V := Real.sq_sqrt hV
  have g := prepared_gram ha hb hB h1 hU
  have hfirst (i : Fin 4) (hi : i ≠ 3) :
      1-(J*letters4 W i).trace.re = (V+t^2)/3 := by
    rw [show W = prepared a b s t u v from rfl,selected a b s t u v i hi,ha]
    linarith
  have hlast : 1-(J*letters4 W 3).trace.re = v^2 := by
    rw [show W = prepared a b s t u v from rfl,omitted a b s t u v]
    linarith
  refine ⟨W,diag_weighted.mpr ?_,g,?_,hfirst,hlast⟩
  · intro i
    have hd : fullGram W i i = 1 := by
      rw [show W = prepared a b s t u v from rfl,g,gram3,chart_diag]
    rw [fullGram,Matrix.smul_apply,smul_eq_mul] at hd
    linear_combination (1/4:ℂ)*hd
  · rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum,Fin.sum_univ_four]
    linarith [hfirst 0 (by decide), hfirst 1 (by decide), hfirst 2 (by decide)]

end
end Birrell.Decode.Cross

