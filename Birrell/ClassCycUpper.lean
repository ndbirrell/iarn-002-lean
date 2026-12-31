module

public import Birrell.ClassCycLower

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

variable {X : Matrix ι (Fin 3) ℂ} {F : M 3 3} {s : Fin 3 → ℝ}

omit [DecidableEq ι] in
private theorem phases (h : FlatBasis X F s) (hs : Antitone s) :
    ∃ z : Fin 3 → ℂ, (∀ i, star (z i)*z i = (s i:ℂ)) ∧
      (∑ i,z i)=↑(max (Real.sqrt (s 0)-Real.sqrt (s 1)-Real.sqrt (s 2)) 0) := by
  have r (i) : Real.sqrt (s i)^2=s i := Real.sq_sqrt (h.nn i)
  rcases (h.nn 1).eq_or_lt with e|p
  · have a : s 2=0 := le_antisymm ((hs (by decide : (1:Fin 3)≤2)).trans e.ge) (h.nn 2)
    refine ⟨![Real.sqrt (s 0),0,0],?_,?_⟩
    · intro i;fin_cases i <;> simp [a,← e,← sq]
      exact_mod_cast r 0
    · simp [a,← e,Fin.sum_univ_three]
  obtain ⟨u,q,v,hu,hq,hv,t⟩ := loss_phases (Real.sqrt_pos.mpr p) (Real.sqrt_nonneg (s 2))
    (Real.sqrt_le_sqrt (hs (by decide : (0:Fin 3)≤1)))
    (Real.sqrt_le_sqrt (hs (by decide : (0:Fin 3)≤2)))
  rw [r] at hu hq hv
  refine ⟨![u,q,v],?_,by simpa [Fin.sum_univ_three] using t⟩
  intro i;fin_cases i
  · exact hu
  · exact hq
  · exact hv

private theorem mr {n : Type} [Fintype n] (Y : Matrix n (Fin 3) ℂ) (R G : Sq)
    (g : Yᴴ*Y=G) (u : G*R*G=G) : Y*R*G=Y := by
  let L := R*G-1
  have t : G*L = 0 := by rw [show L = R*G-1 from rfl,Matrix.mul_sub,
    Matrix.mul_one,← Matrix.mul_assoc,u,sub_self]
  have z : Y*L = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero,conjTranspose_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc Lᴴ,g,Matrix.mul_assoc,t,Matrix.mul_zero]
  rw [show L = R*G-1 from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc] at z
  exact sub_eq_zero.mp z

private theorem contraction (h : FlatBasis X F s) {B : Sq} (e : Bᴴ*B=Xᴴ*X) :
    ∃ T : Matrix (Fin 3) ι ℂ, T * X = B ∧ Tᴴ * B = X ∧ (1-Tᴴ*T).PosSemidef := by
  let G := Xᴴ*X
  let R := F * Matrix.diagonal (fun i => (s i:ℂ)⁻¹) * Fᴴ
  have r : Rᴴ = R := by
    have v : star (fun i => (s i:ℂ)⁻¹) = (fun i => (s i:ℂ)⁻¹) := by ext i; simp
    simp [R,Matrix.mul_assoc,v]
  have fg : F*Fᴴ=1 := h.unit.2
  
  have d : Fᴴ*G*F=Matrix.diagonal (fun i => (s i:ℂ)) := by
    rw [← h.gram,conjTranspose_mul]
    simp only [G,Matrix.mul_assoc]
  have t : G*R*G=G := by
    have w : Fᴴ*(G*R*G)*F=Fᴴ*G*F := by
      have b : Fᴴ*(G*R*G)*F = (Fᴴ*G*F)*Matrix.diagonal (fun i => (s i:ℂ)⁻¹)*(Fᴴ*G*F) := by
        simp only [R,Matrix.mul_assoc]
      rw [b,d,diagonal_mul_diagonal,diagonal_mul_diagonal]
      simp
    have p (Y : Sq) : F*(Fᴴ*Y*F)*Fᴴ=Y := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,fg,Matrix.one_mul,Matrix.mul_assoc,fg,Matrix.mul_one]
    rw [← p (G*R*G),w,p]
  let T := B*R*Xᴴ
  have a : T*X=B := by
    rw [show T = B*R*Xᴴ from rfl,Matrix.mul_assoc]
    exact mr B R G e t
  have c : Tᴴ*B=X := by
    rw [show T = B*R*Xᴴ from rfl,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,r,← Matrix.mul_assoc,Matrix.mul_assoc,e]
    exact mr X R G rfl t
  have u : T*Tᴴ*T=T := by
    calc
      _ = T*(Tᴴ*B)*R*Xᴴ := by
        conv_lhs => rhs; rw [show T=B*R*Xᴴ from rfl]
        simp only [Matrix.mul_assoc]
      _ = T := by rw [c,a]
  let Q := 1 - Tᴴ*T
  have q : Qᴴ*Q=Q := by
    have m : (Tᴴ*T)*(Tᴴ*T)=Tᴴ*T := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc T,u]
    simp only [Q,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,m]
    abel
  have uQ := posSemidef_conjTranspose_mul_self Q
  rw [q] at uQ
  exact ⟨T,a,c,uQ⟩

private theorem realize (h : FlatBasis X F s) {B : Sq} (e : Bᴴ*B=Xᴴ*X) :
    ∃ D : Fin 3 → Mat, ThreePOVM D ∧ ∀ i, (Xᴴ*D i*X) i i = star (B i i)*B i i := by
  obtain ⟨T,t,u,q⟩ := contraction h e
  let P : Fin 3 → Sq := fun i => Matrix.single i i 1
  let E := fun i => Tᴴ*P i*T
  have p (i) : (E i).PosSemidef := by
    have hp : (P i).PosSemidef := by simpa [P] using posSemidef_conjTranspose_mul_self (P i)
    exact hp.conjTranspose_mul_mul_same T
  have ps : P 0 + P 1 + P 2 = 1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.single,Matrix.one_apply]
  have es : E 0 + E 1 + E 2 = Tᴴ*T := by
    simp only [E,← Matrix.add_mul,← Matrix.mul_add,ps,Matrix.mul_one]
  let D : Fin 3 → Mat := ![E 0 + (1-Tᴴ*T),E 1,E 2]
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro i;fin_cases i
    · exact (p 0).add q
    · exact p 1
    · exact p 2
  · rw [Fin.sum_univ_three]
    change E 0 + (1-Tᴴ*T) + E 1 + E 2 = 1
    rw [← es]
    abel
  intro i
  have l : Xᴴ*D i*X = Xᴴ*E i*X := by
    fin_cases i
    · change Xᴴ*(E 0+(1-Tᴴ*T))*X=_
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc Xᴴ (1-Tᴴ*T),
        Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc Tᴴ,t,u,sub_self,Matrix.mul_zero,add_zero]
      rfl
    · rfl
    · rfl
  have b : Xᴴ*E i*X=Bᴴ*P i*B := by
    unfold E;rw [← t,conjTranspose_mul];simp only [Matrix.mul_assoc]
  rw [l,b]
  fin_cases i <;> simp [P,Matrix.mul_apply,Matrix.single,Fin.sum_univ_three]

/-- Exact realization in the original space, including singular tuples. -/
theorem exclusion_attains (h : FlatBasis X F s) (hs : Antitone s) :
    ∃ D : Fin 3 → Mat, ThreePOVM D ∧ exclusionSum X D = triLoss s := by
  obtain ⟨z,hz,v⟩ := phases h hs
  let B := F*Matrix.diagonal z*Fᴴ
  have u : F*Fᴴ=1 := h.unit.2
  have t : Fᴴ*F=1 := h.unit.1
  have e : Bᴴ*B = Xᴴ*X := by
    have k : B*F = F*Matrix.diagonal z := by
      rw [show B=F*Matrix.diagonal z*Fᴴ from rfl, Matrix.mul_assoc,t,Matrix.mul_one]
    have m : Fᴴ*(Bᴴ*B)*F = Fᴴ*(Xᴴ*X)*F := by
      have o : (B*F)ᴴ*(B*F)=(X*F)ᴴ*(X*F) := by
        rw [k,h.gram,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Fᴴ,t,
          Matrix.mul_one,diagonal_conjTranspose,diagonal_mul_diagonal]
        simp
        exact hz
      simpa only [conjTranspose_mul,Matrix.mul_assoc] using o
    have p (Y : Sq) : F*(Fᴴ*Y*F)*Fᴴ=Y := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.one_mul,Matrix.mul_assoc,u,Matrix.mul_one]
    rw [← p (Bᴴ*B),m,p]
  obtain ⟨D,p,q⟩ := realize h e
  let a := max (Real.sqrt (s 0)-Real.sqrt (s 1)-Real.sqrt (s 2)) 0
  have b (i) : B i i = (a:ℂ)/3 := by
    change (F*Matrix.diagonal z*Fᴴ) i i = _
    rw [Matrix.mul_apply,← show (∑ i,z i)=(a:ℂ) from v,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal,conjTranspose_apply]
    linear_combination z k * h.flat i k
  refine ⟨D,p,?_⟩
  change (∑ i,((Xᴴ*D i*X) i i).re)=a^2/3
  simp [q,b,Complex.mul_re]
  ring

end
end Birrell.Decode.Classify

