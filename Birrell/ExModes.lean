module

public import Birrell.ExOrbit

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Triple
local notation "Sq" => M 4 4

def rawK : Sq :=
  !![0,Complex.I,-Complex.I,1;-Complex.I,0,Complex.I,1;
    Complex.I,-Complex.I,0,1;1,1,1,0]

def normalK : Sq := (↑(Real.sqrt 3/3):ℂ) • rawK
def W : Sq := 1-axis 3
def Hrot : Sq := W*normalK*W

theorem cyclic_modes :
    ∃ U Q V : Sq, Mode 3 U ∧ Mode 3 Q ∧ Mode 3 V ∧
      U + Q + V = W ∧ Hrot*U = U ∧ Hrot*Q = 0 ∧ Hrot*V = -V := by
  have k2 : rawK*rawK = (3:ℂ) • (1:Sq) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      norm_num [rawK,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  have h : rawKᴴ=rawK := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [rawK]
  have e : (Real.sqrt 3/3)*(Real.sqrt 3/3) = 1/3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  apply split_modes normalK
  · simp [normalK,h]
  · rw [normalK,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,e,
      k2,smul_smul];norm_num
  · intro i;fin_cases i <;> simp [normalK,rawK]
  · intro i j ne
    have n : Complex.normSq (rawK i j)=1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | simp [rawK]
    rw [normalK,Matrix.smul_apply,smul_eq_mul,map_mul,n,mul_one,Complex.normSq_ofReal,e]

set_option maxHeartbeats 3000000 in
theorem triple_formula {H : Sq} (h : cyclic H) (hh : H.IsHermitian) (ht : ∀ i,H i i=1) :
    let x := (H 0 1).re
    let y := (H 0 1).im
    W*H*W = ((↑(1+2*x:ℝ):ℂ) • W + (↑(Real.sqrt 3*y):ℂ) • Hrot) -
      (↑(3*x:ℝ):ℂ) • (Hrot*Hrot) := by
  let L := W*rawK*W
  have r : Hrot = (↑(Real.sqrt 3/3):ℂ) • L := by
    rw [Hrot,normalK,Matrix.mul_smul,Matrix.smul_mul]
  have t : (Real.sqrt 3:ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  dsimp only
  rw [r,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,smul_smul]
  have a : (↑(Real.sqrt 3*(H 0 1).im):ℂ)*↑(Real.sqrt 3/3) = ↑(H 0 1).im := by
    push_cast;linear_combination (↑(H 0 1).im:ℂ)/3*t
  have b : (↑(3*(H 0 1).re):ℂ)*↑(Real.sqrt 3/3)*↑(Real.sqrt 3/3) =
      ↑(H 0 1).re := by push_cast;linear_combination (↑(H 0 1).re:ℂ)/3*t
  rw [a,b]
  have z : H 1 2 = H 0 1 := h 0 1
  have u : H 2 0 = H 0 1 := (h 1 2).trans z
  have w : H 1 0 = star (H 0 1) := (hh.apply 1 0).symm
  have v : H 2 1 = star (H 0 1) := (hh.apply 2 1).symm.trans (by rw [z])
  have d : H 0 2 = star (H 0 1) := (hh.apply 0 2).symm.trans (by rw [u])
  have c : star (H 0 1) = ↑(H 0 1).re - ↑(H 0 1).im*Complex.I := by
    apply Complex.ext <;> simp
  have l : L = !![0,Complex.I,-Complex.I,0;-Complex.I,0,Complex.I,0;
    Complex.I,-Complex.I,0,0;0,0,0,0] := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [L,W,axis,rawK,Matrix.single,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four]
  rw [l]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [W,axis,Matrix.single,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,
      ht,z,u,w,v,d,c] <;> ring_nf
  all_goals linear_combination -Complex.re_add_im (H 0 1)

end
end Birrell.Decode
