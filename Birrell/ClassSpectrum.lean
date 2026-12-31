module

public import Birrell.ClassResponses
public import Birrell.ExCompress

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local notation "Cols" => Matrix ι (Fin 4) ℂ
variable {P : Matrix ι ι ℂ} {O : Fin 3 → Matrix ι ι ℂ} {ρ : Fin 4 → Matrix ι ι ℂ}
    {A : Matrix ι (Fin 4) ℂ} {e : ℝ} {u : Fin 3 → ℝ}

/-- The physical spectrum and its specified top plane. At zero cost the
lower eigenspace need not have dimension two. -/
def PhysicalSpectrum (e : ℝ) (P H : Mat) : Prop :=
  ∃ Q : Mat, IsStarProjection Q ∧ P*Q=0 ∧
    Q.rank ≤ 2 ∧ (0 < e → Q.rank = 2) ∧
    H = (((1-e)/2:ℝ):ℂ) • P + ((e/2:ℝ):ℂ) • Q

theorem cost_of_top {H : Mat} (hp : IsStarProjection P) (hr : P.rank=2)
    (top : H*P = (((1-e)/2:ℝ):ℂ) • P) : projectorCost P H = e := by
  rw [projectorCost,trace_mul_comm,top,trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,projection_rank_trace hp,hr]
  push_cast
  ring

theorem unique_plane (lo : 0 ≤ e) (lt : e < 1/2) (hp : IsStarProjection P)
    (hr : P.rank=2) (s : Paired e P A) :
    (∀ i, (Aᴴ*P*A) i i = ((1-e:ℝ):ℂ)/4) ∧
    ∀ R : Mat, IsStarProjection R → R.rank ≤ 2 →
      e ≤ projectorCost R (A*Aᴴ) ∧ (projectorCost R (A*Aᴴ)=e ↔ R=P) := by
  obtain ⟨hw,⟨V,hg⟩,top⟩ := s
  have ho : Ordered e 0 0 := ⟨lo,lt.le,le_rfl,le_rfl,lo,by linarith⟩
  obtain ⟨T,ht,f,g⟩ := transport ho.nn hg
  have z := cost_of_top hp hr top
  have p := (plane_bound ho ht hp hr.le f).2 lt rfl rfl z
  constructor
  · rw [p];exact (spectral_top ho lt f g hw).2
  intro R r k
  obtain ⟨a,b⟩ := plane_bound ho ht r k f
  exact ⟨a,fun h => (b lt rfl rfl h).trans p.symm, fun h => h.symm ▸ z⟩

private theorem second_plane {H Q : Mat}
    (lo : 0 ≤ e) (hp : IsStarProjection P) (hr : P.rank=2)
    (hh : H.IsHermitian) (tr : H.trace=1) (hq : Q.IsHermitian)
    (top : H*P = (((1-e)/2:ℝ):ℂ) • P)
    (low : H*Q = ((e/2:ℝ):ℂ) • Q)
    (sum : H = (((1-e)/2:ℝ):ℂ) • P + ((e/2:ℝ):ℂ) • Q) :
    PhysicalSpectrum e P H := by
  rcases lo.eq_or_lt with z|he
  · subst e
    refine ⟨0,?_,by simp,by simp,by simp,?_⟩
    · exact ⟨show (0:Mat)*0=0 by simp,show (0:Mat)ᴴ=0 by simp⟩
    · simpa using sum
  have nz : ((e/2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show e/2 ≠ 0 by positivity)
  have pq : P*Q = 0 := by
    have t := congrArg Matrix.conjTranspose top
    rw [conjTranspose_mul,show Pᴴ=P from hp.isSelfAdjoint,hh.eq,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,show Pᴴ=P from hp.isSelfAdjoint,sum,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
      show P*P=P from hp.isIdempotentElem] at t
    exact (smul_eq_zero.mp (add_eq_left.mp t)).resolve_left nz
  have q : IsStarProjection Q := by
    refine ⟨?_,hq⟩
    change Q*Q=Q
    rw [sum,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,pq,smul_zero,zero_add] at low
    exact smul_right_injective _ nz low
  have qr : Q.rank = 2 := by
    have t := congrArg Complex.re tr
    rw [sum,trace_add,Complex.add_re,trace_smul,trace_smul] at t
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      projection_rank_trace hp,projection_rank_trace q,hr,Complex.one_re] at t
    push_cast at t
    have x : (Q.rank:ℝ)=2 := by apply mul_left_cancel₀ he.ne';linarith
    exact_mod_cast x
  exact ⟨Q,q,pq,qr.le,fun _ => qr,sum⟩

theorem physical_spectrum (lo : 0 ≤ e) (lt : e < 1/2)
    (hp : IsStarProjection P) (hr : P.rank=2) (s : Paired e P A) :
    PhysicalSpectrum e P (A*Aᴴ) := by
  obtain ⟨hw,⟨V,hg⟩,top⟩ := s
  have ho : Ordered e 0 0 := ⟨lo,lt.le,le_rfl,le_rfl,lo,by linarith⟩
  obtain ⟨T,ht,f,g⟩ := transport ho.nn hg
  let X := frame V (spec e 0 0)
  let D : M 4 4 := Matrix.diagonal fun i => (spec e 0 0 i:ℂ)
  let N := 1-J
  have n : N.IsHermitian := isHermitian_one.sub (J_proj.isSelfAdjoint)
  have p := (plane_bound ho ht hp hr.le f).2 lt rfl rfl (cost_of_top hp hr top)
  have y : Aᴴ*T=Xᴴ := by rw [← show Tᴴ*A=X from g,conjTranspose_mul,conjTranspose_conjTranspose]
  have x : X*Xᴴ=D := frame_mean V ho.nn
  have d : D = (((1-e)/2:ℝ):ℂ) • J + ((e/2:ℝ):ℂ) • N := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [N,D,J,spec]
  have z : D*N=((e/2:ℝ):ℂ) • N := by
    have a : J*N=0 := by rw [show N=1-J from rfl,Matrix.mul_sub,Matrix.mul_one,
      show J*J=J from J_proj.isIdempotentElem,sub_self]
    have b : N*N=N := J_proj.one_sub.isIdempotentElem
    rw [d,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,a,b,smul_zero,zero_add]
  refine second_plane lo hp hr (posSemidef_self_mul_conjTranspose _).isHermitian (mean_trace hw)
    (Matrix.isHermitian_mul_mul_conjTranspose T n) top ?_ ?_
  · have t : A*Aᴴ*T=T*D := by
      rw [Matrix.mul_assoc,y,show A*Xᴴ=T*D by rw [← show T*X=A from f,Matrix.mul_assoc,x]]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t,Matrix.mul_assoc T,z,
      Matrix.mul_smul,Matrix.smul_mul]
  · rw [p,← show T*X=A from f,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc T X,x,d,Matrix.mul_add,Matrix.add_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul]

end
end Birrell.Decode.Classify
