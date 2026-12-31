module

public import Birrell.CurvFunctional

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

variable {A : Mat} {V : unitary Mat} {q a b : ℝ}

theorem critical_square : (1-2*critical)^2 = 3/4 := by
  unfold critical
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

def best (A : Mat) := 1/2 + (∑ j,bias A j)/6
def penalty (A : Mat) (q : ℝ) := slack critical q (best A)

theorem penalty_decomp (A : Mat) (q : ℝ) : penalty A q =
    gap A q + (∑ j,(C critical-bias A j)^2) + 8*(q-critical)^2 := by
  rw [penalty,best,as_margin critical_range.1.le critical_range.2.le]
  simp only [margin,gap,S,Fin.sum_univ_three]
  ring

structure Control (A : Mat) (q a b t : ℝ) : Prop where
  nonneg : 0 ≤ t
  tail : |q-critical| ≤ t
  split : Real.sqrt (a^2+b^2) ≤ 6*t
  top : |a| ≤ 6*t
  low : |b| ≤ 6*t
  pair : ∀ i j, i ≠ j → |overlap A i j-1/4| ≤ 73*t

theorem control (ha : WeightedFour A) (ho : Ordered q a b)
    (he : Aᴴ*A=spectralMat V (spec q a b)) :
    0 ≤ penalty A q ∧ Control A q a b (Real.sqrt (penalty A q)) := by
  obtain ⟨g,_,r⟩ := gram_bound ha ho he
  have gn : 0 ≤ gap A q := (show 0 ≤ (a^2+b^2)/32 by positivity).trans g
  have n := Finset.sum_nonneg (s:=Finset.univ)
    (fun j _ => sq_nonneg (C critical-bias A j))
  have p := penalty_decomp A q
  have hp : 0 ≤ penalty A q := by linarith [sq_nonneg (q-critical)]
  let t := Real.sqrt (penalty A q)
  have tn : 0 ≤ t := Real.sqrt_nonneg _
  have ts : t^2 = penalty A q := Real.sq_sqrt hp
  have b1 : |q-critical| ≤ t := by nlinarith [sq_abs (q-critical),sq_nonneg (q-critical)]
  have b2 : Real.sqrt (a^2+b^2) ≤ 6*t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_nonneg (q-critical)]⟩
  refine ⟨hp,tn,b1,b2,?_,?_,fun i j ne => ?_⟩
  · exact (show |a| ≤ Real.sqrt (a^2+b^2) by rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (by nlinarith)).trans b2
  · exact (show |b| ≤ Real.sqrt (a^2+b^2) by rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (by nlinarith)).trans b2
  obtain ⟨l,h⟩ := pair_index i j ne
  have z := r l i j ne h
  have e : |overlap A i j + 4*(1-q)*q - (bias A l)^2| ≤ 66*t := by
    refine z.trans ?_
    nlinarith [mul_nonneg ho.q0 (Real.sqrt_nonneg (a^2+b^2))]
  have dev : |C critical - bias A l| ≤ t := by
    have y : (C critical-bias A l)^2 ≤ ∑ k,(C critical-bias A k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (C critical-bias A k)) (Finset.mem_univ l)
    nlinarith [sq_abs (C critical-bias A l),sq_nonneg (q-critical)]
  have bs : bias A l ≤ 2 := by
    have y : (bias A l)^2 ≤ ∑ k,(bias A k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ _)
    unfold gap S at gn
    nlinarith [sq_nonneg (1-2*q)]
  have cp := C_pos critical_range.1.le critical_range.2.le
  have cl := C_le critical_range.1.le critical_range.2.le
  have de : |(C critical)^2-(bias A l)^2| ≤ t*3 := by
    rw [sq_sub_sq,abs_mul,mul_comm _ |C critical-bias A l|]
    exact mul_le_mul dev (abs_le.mpr (by constructor <;> linarith [bias_nn A l]))
      (abs_nonneg _) tn
  have dq : |(q-critical)*(1-q-critical)| ≤ t := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
      (by constructor <;> linarith [critical_range.1,critical_range.2,ho.q0,ho.qh]))).trans b1
  have cs := C_sq critical_range.1.le critical_range.2.le
  unfold S at cs
  rw [abs_le] at de dq e ⊢
  constructor <;> linarith [critical_square]

end
end Birrell.Decode
