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

theorem cyclic_chart (p : Triple) : cyclic (chart (replicate3 p)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem upper_commutes {s : Fin 4 → ℝ} (hs : Antitone s)
    (sep : s 2 < s 1) {T : Mat}
    (h : (Matrix.diagonal fun i => (s i : ℂ)) * T = T * Matrix.diagonal fun i => (s i : ℂ)) :
    J*T=T*J := by
  ext i j : 2
  have z := congrArg (fun X : Mat => X i j) h
  simp only [diagonal_mul,mul_diagonal] at z
  by_cases n : T i j = 0
  · simp [J,n]
  have eq : s i = s j := Complex.ofReal_injective (mul_right_cancel₀ n (z.trans (mul_comm _ _)))
  have sub (r t : Fin 4) (hr : r ≤ 1) (ht : 2 ≤ t) : s t < s r :=
    lt_of_le_of_lt (hs ht) (sep.trans_le (hs hr))
  have c : ![(1:ℂ),1,0,0] i = ![1,1,0,0] j := by
    have v (k : Fin 4) : ![(1:ℂ),1,0,0] k = if k ≤ 1 then 1 else 0 := by
      fin_cases k <;> simp
    have t : i ≤ 1 ↔ j ≤ 1 := by
      constructor
      · intro l
        by_contra m
        exact (sub i j l (by omega)).ne eq.symm
      · intro l
        by_contra m
        exact (sub j i l (by omega)).ne eq
    simp only [v,t]
  simp only [J,diagonal_mul,mul_diagonal,c,mul_comm]

theorem plane_cycle {B : Mat} (g : cyclic (Bᴴ * B)) (u : IsUnit (Bᴴ * B))
    {s : Fin 4 → ℝ} (hs : Antitone s) (sep : s 2 < s 1)
    (d : B*Bᴴ = Matrix.diagonal fun i => (s i : ℂ)) :
    cyclic (Bᴴ * J * B) := by
  let e := rotateLabels
  let X := B.submatrix id e
  have xx : Xᴴ*X = Bᴴ*B := by
    rw [show X = B.submatrix id e from rfl,conjTranspose_submatrix,
      ← submatrix_mul _ _ e id e Function.bijective_id]
    exact Matrix.ext g
  have x : X*Xᴴ=B*Bᴴ := by
    rw [show X = B.submatrix id e from rfl,conjTranspose_submatrix,submatrix_mul_equiv]
    rfl
  have cm : J*(X*Bᴴ) = X*Bᴴ*J := by
    apply upper_commutes hs sep
    rw [← d,← x,← Matrix.mul_assoc,Matrix.mul_assoc X Xᴴ X,xx,x]
    simp only [Matrix.mul_assoc]
  have jd : (B*Bᴴ)*J=J*(B*Bᴴ) := by
    rw [d,J,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  have eq : Xᴴ*J*X=Bᴴ*J*B := by
    apply u.mul_left_inj.mp
    calc
      _ = Xᴴ * (J*(X*Bᴴ)) * B := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [cm,← Matrix.mul_assoc,← Matrix.mul_assoc,xx]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc Bᴴ B Bᴴ,Matrix.mul_assoc Bᴴ _ J,jd]
        simp only [Matrix.mul_assoc]
  have r : Xᴴ*J*X = (Bᴴ*J*B).submatrix e e := by
    change (B.submatrix id e)ᴴ * J.submatrix id id * B.submatrix id e = _
    rw [conjTranspose_submatrix,← submatrix_mul _ _ e id id Function.bijective_id,
      ← submatrix_mul _ _ e id e Function.bijective_id]
  rw [r] at eq
  exact fun i j => congrArg (fun Y : Mat => Y i j) eq

end
end Birrell.Decode
