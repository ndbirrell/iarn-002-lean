module

public import Birrell.BrLossPhases

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology Triple
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Sq" => M 4 4

private theorem loss_orth {U V : Sq} (hu : Mode 3 U) {a b : ℂ}
    (ha : Hrot*U=a • U) (hb : Hrot*V=b • V) (h : star a ≠ b) :
    U*V=0 := by
  have k : normalKᴴ=normalK := by
    have e : rawKᴴ=rawK := by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [rawK]
    simp [normalK,e]
  have r : Hrotᴴ=Hrot := by simp [Hrot,W,k,Matrix.mul_assoc]
  have e := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul,r,hu.herm,conjTranspose_smul,hu.herm] at e
  have t : (star a-b) • (U*V) = 0 := by
    rw [sub_smul,← Matrix.smul_mul,← e,Matrix.mul_assoc,hb,Matrix.mul_smul,sub_self]
  exact (smul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr h)

theorem loss_factor {H : Sq} (ch : cyclic H) (hh : H.IsHermitian) (hd : ∀ i,H i i=1)
    {u q v : ℂ} (a : star u*u=↑(1-(H 0 1).re+Real.sqrt 3*(H 0 1).im : ℝ))
    (b : star q*q=↑(1+2*(H 0 1).re : ℝ))
    (c : star v*v=↑(1-(H 0 1).re-Real.sqrt 3*(H 0 1).im : ℝ)) :
    ∃ B : Sq, Bᴴ*B = W*H*W ∧ axis 3 * B = 0 ∧ ∀ i : Fin 4, i ≠ 3 → B i i = (u+q+v)/3 := by
  obtain ⟨U,Q,V,hu,hq,hv,sum,eu,eq,ev⟩ := cyclic_modes
  have e1 : Hrot*U=(1:ℂ) • U := by simpa using eu
  have e2 : Hrot*Q=(0:ℂ) • Q := by simpa using eq
  have e3 : Hrot*V=(-1:ℂ) • V := by simpa using ev
  have uq := loss_orth hu e1 e2 (by simp)
  have uv := loss_orth hu e1 e3 (by norm_num)
  have qv := loss_orth hq e2 e3 (by simp)
  have qu := loss_orth hq e2 e1 (by simp)
  have vu := loss_orth hv e3 e1 (by norm_num)
  have vq := loss_orth hv e3 e2 (by simp)
  have ww : W*W = W := by
    unfold W
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,axis_square,sub_self,sub_zero]
  have e : Hrot = U-V := by
    calc
      _ = Hrot * W := by unfold Hrot; rw [Matrix.mul_assoc _ W W,ww]
      _ = _ := by rw [← sum,Matrix.mul_add,Matrix.mul_add,eu,eq,ev,add_zero,sub_eq_add_neg]
  have e' : Hrot*Hrot=U+V := by
    rw [e,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,hu.square,hv.square,vu,uv]
    abel
  refine ⟨u • U+q • Q+v • V,?_,?_,?_⟩
  · simp only [conjTranspose_add,conjTranspose_smul,hu.herm,hq.herm,hv.herm,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,hu.square,hq.square,hv.square,
      uq,uv,qv,qu,vu,vq,smul_zero,add_zero,zero_add,smul_smul,mul_comm u (star u),mul_comm q (star q),mul_comm v (star v),a,b,c]
    rw [triple_formula ch hh hd,e',e,←sum]
    push_cast
    module
  · have t {R : Sq} (hr : Mode 3 R) : axis 3 * R = 0 := by
      simpa [hr.herm] using congrArg Matrix.conjTranspose hr.miss
    simp only [Matrix.mul_add,Matrix.mul_smul,t hu,t hq,t hv,smul_zero,zero_add]
  · intro i hi
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hu.uniform i hi,hq.uniform i hi,
      hv.uniform i hi]
    ring

end
end Birrell.Decode
