module

public import Birrell.ExFrames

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

/-- The paired nonzero spectrum is recorded in Gram coordinates so that
arbitrary ambient dimension and zero eigenvalues are allowed. -/
def Paired (e : ℝ) (P : Mat) (A : Cols) : Prop :=
  WeightedFour A ∧ (∃ V : unitary (M 4 4), Aᴴ*A = spectralMat V (spec e 0 0)) ∧
    A*Aᴴ*P = (((1-e)/2:ℝ):ℂ) • P

def Best (ρ : Fin 4 → Mat) (O : Fin 3 → Mat) :=
  ∀ j, |response (withPrior ρ) O j| = traceNorm (walsh (withPrior ρ) j)

def SphereSeed (e : ℝ) (b : Fin 3 → ℝ) (ρ : Fin 4 → Mat) (P : Mat) (O : Fin 3 → Mat) :=
  (∃ A, (∀ i, withPrior ρ i = pureLetters A i) ∧ Paired e P A) ∧
    Best ρ O ∧ response (withPrior ρ) O = b

omit [DecidableEq ι] in
theorem spectral_top {q : ℝ} (ho : Ordered q 0 0) (lt : q < 1/2)
    {V : unitary (M 4 4)} {T A : Matrix ι (Fin 4) ℂ}
    (he : T * frame V (spec q 0 0) = A) (hf : Tᴴ*A = frame V (spec q 0 0))
    (ha : WeightedFour A) :
    A*Aᴴ*(T*J*Tᴴ) = (((1-q)/2:ℝ):ℂ) • (T*J*Tᴴ) ∧ (∀ i : Fin 4, (Aᴴ*(T*J*Tᴴ)*A) i i = ((1-q:ℝ):ℂ)/4) := by
  let s := spec q 0 0
  let X := frame V s
  let D : M 4 4 := Matrix.diagonal fun i => (s i : ℂ)
  have xx : X*Xᴴ=D := frame_mean V ho.nn
  have f : Aᴴ*T=Xᴴ := by rw [← show Tᴴ*A=X from hf,conjTranspose_mul,conjTranspose_conjTranspose]
  have d : D*J = (((1-q)/2:ℝ):ℂ) • J := by
    rw [show D = Matrix.diagonal fun i => (s i : ℂ) from rfl,J,diagonal_mul_diagonal,← diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp [s,spec]
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A,f,
      show A*Xᴴ=T*D by rw [← he,Matrix.mul_assoc,← xx],
      Matrix.mul_assoc T,d,Matrix.mul_smul,Matrix.smul_mul]
  have g : Aᴴ*A=Xᴴ*X := by
    calc
      _ = Aᴴ*(T*X) := by rw [show T*X=A from he]
      _ = _ := by rw [← Matrix.mul_assoc,f]
  have p : Aᴴ*(T*J*Tᴴ)*A = Xᴴ*J*X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f,Matrix.mul_assoc _ Tᴴ,hf]
  have id : ((1-2*q:ℝ):ℂ) • (Aᴴ*(T*J*Tᴴ)*A) =
      ((1-q:ℝ):ℂ) • (Aᴴ*A - ((q/2:ℝ):ℂ) • (1:M 4 4)) := by
    rw [p,g]
    have mid : ((1-2*q:ℝ):ℂ) • (scaled s * J * scaled s) =
        ((1-q:ℝ):ℂ) • (D - ((q/2:ℝ):ℂ) • (1:M 4 4)) := by
      have eq : scaled s * J = J * scaled s := by
        rw [scaled,J,diagonal_mul_diagonal,diagonal_mul_diagonal]
        simp [mul_comm]
      rw [eq,Matrix.mul_assoc,scaled_sq ho.nn]
      change ((1-2*q:ℝ):ℂ) • (J*D) = _
      have jd : J*D=D*J := by simp [D,J,diagonal_mul_diagonal,mul_comm]
      rw [jd,d]
      ext i k : 2
      by_cases h : i=k
      · subst k
        fin_cases i <;> simp [J,D,s,spec] <;> ring
      · simp [D,J,h]
    have z := congrArg (fun H : M 4 4 => (V : M 4 4)*H*(V : M 4 4)ᴴ) mid
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      show (V : M 4 4)*(V : M 4 4)ᴴ=1 from V.property.2] at z
    rw [show Xᴴ*X = spectralMat V s from frame_gram V ho.nn]
    simpa only [X,frame,conjTranspose_mul,scaled_herm,conjTranspose_conjTranspose,
      spectralMat,D,Matrix.mul_assoc] using z
  have nz : ((1-2*q:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show 1-2*q ≠ 0 by linarith)
  intro i
  apply mul_left_cancel₀ nz
  have z := congrFun (congrFun id i) i
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,diag_weighted.mp ha,one_apply_eq] at z
  rw [z]; push_cast; ring

omit [DecidableEq ι] in
theorem one_letter {A B : Matrix ι (Fin 4) ℂ} {e : ℝ} (lt : e < 1/2)
    (hp : IsStarProjection P) (ha : ∀ j : Fin 4, (Aᴴ*P*A) j j = ((1-e:ℝ):ℂ)/4)
    (hb : ∀ j : Fin 4, (Bᴴ*P*B) j j = ((1-e:ℝ):ℂ)/4)
    (i : Fin 4) (h : pureLetters A i * P = pureLetters B i * P) :
    pureLetters A i = pureLetters B i := by
  have h' := congrArg Matrix.conjTranspose h
  simp only [ray_outer,conjTranspose_mul,conjTranspose_conjTranspose,
    show Pᴴ=P from hp.isSelfAdjoint] at h'
  rw [← ray_outer,← ray_outer] at h'
  have k : (Aᴴ*P*A) i i • pureLetters A i = (Bᴴ*P*B) i i • pureLetters B i := by
    rw [← ray_pin,← ray_pin,h,Matrix.mul_assoc,h',← Matrix.mul_assoc]
  rw [ha,hb] at k
  have n : ((1-e:ℝ):ℂ)/4 ≠ 0 := div_ne_zero (by exact_mod_cast (show 1-e ≠ 0 by linarith)) (by norm_num)
  exact smul_right_injective _ n k

theorem paired_margin {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hp : IsStarProjection P) (hr : P.rank ≤ 2)
    (hO : ∀ j, BinaryObservable (O j)) (u : Fin 3 → ℝ)
    {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    0 ≤ margin e u (response (pureLetters A) O) (projectorCost P (A*Aᴴ)) ∧
    (e < 1/2 →
      margin e u (response (pureLetters A) O) (projectorCost P (A*Aᴴ)) = 0 →
      A*Aᴴ*P = (((1-e)/2:ℝ):ℂ) • P ∧ (∀ i : Fin 4, (Aᴴ*P*A) i i = ((1-e:ℝ):ℂ)/4) ∧
      (∃ V : unitary (M 4 4), Aᴴ*A = spectralMat V (spec e 0 0)) ∧ projectorCost P (A*Aᴴ) = e) := by
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  obtain ⟨T,ht,f,g⟩ := transport ho.nn he
  obtain ⟨hc,eq⟩ := plane_bound ho ht hp hr f
  have hx : WeightedFour (frame V (spec q a b)) := by
    rw [diag_weighted,frame_gram V ho.nn,← he]
    exact diag_weighted.mp ha
  have hh := tangent lo hi hx ho (frame_gram V ho.nn) hc u (response (pureLetters A) O)
    (fun j => by rw [← f];exact cmp_bound (hO j) ht _ j)
  refine ⟨hh.1,?_⟩
  intro lt hz
  obtain ⟨rfl,ct,rfl,rfl,_⟩ := hh.2 lt hz
  obtain ⟨top,diag⟩ := spectral_top ho lt f g ha
  rw [← eq lt rfl rfl ct] at top diag
  exact ⟨top,diag,⟨V,he⟩,ct⟩

end
end Birrell.Decode.Classify
