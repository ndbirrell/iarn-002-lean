module

public import Birrell.ClassSigns

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

set_option maxHeartbeats 3400000
local notation "Sq" => M 4 4

def signDiag (j : Fin 3) : Sq := Matrix.diagonal (fun i => (signD j i:ℂ))

def invol (G : Sq) (j : Fin 3) :=
  (1/2:ℂ) • signDiag j + signDiag j * G - G * signDiag j

private theorem centered_square {G : Sq} {V : unitary Sq} {e : ℝ}
    (hg : G = spectralMat V (spec e 0 0)) :
    (G - (1/4:ℂ) • (1:Sq)) * (G - (1/4:ℂ) • (1:Sq)) =
      (((1-2*e)^2/16:ℝ):ℂ) • (1:Sq) := by
  let z := fun i => spec e 0 0 i - 1/4
  have hv : (V:Sq) * (V:Sq)ᴴ = 1 := V.property.2
  have c : G - (1/4:ℂ) • (1:Sq) = spectralMat V z := by
    rw [hg,spectralMat,spectralMat]
    have d : Matrix.diagonal (fun i => (z i:ℂ)) =
        Matrix.diagonal (fun i => (spec e 0 0 i:ℂ)) - (1/4:ℂ) • (1:Sq) := by
      ext i k : 2
      by_cases h : i = k <;> simp [h,z]
    rw [d,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hv]
  rw [c,spectral_mul,spectralMat]
  have d : Matrix.diagonal (fun i => ((z i * z i:ℝ):ℂ)) =
      (((1-2*e)^2/16:ℝ):ℂ) • (1:Sq) := by
    ext i k : 2
    by_cases h : i=k
    · subst k
      fin_cases i <;> norm_num [z,spec] <;> ring
    · simp [h]
  rw [d,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hv]

private theorem diag_square (j : Fin 3) : signDiag j * signDiag j = 1 := by
  rw [signDiag,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  fin_cases j <;> fin_cases i <;> norm_num [signD]

private theorem diag_herm (j : Fin 3) : (signDiag j)ᴴ = signDiag j := by
  simp [signDiag]

variable {H : Sq} {r a : ℂ} (j : Fin 3)

private theorem weighted_diagonal (hd : ∀ i,H i i = 0)
    (hs : H*H=r • (1:Sq))
    (hn : ∀ i k, i ≠ k → signD j i = signD j k → H i k * H k i = a) (i : Fin 4) :
    (H * signDiag j * H) i i = (2*a-r) * (signD j i:ℂ) := by
  have term (k : Fin 4) :
      (H * signDiag j) i k * H k i + H i k * H k i * (signD j i:ℂ) =
      (if i=k then 0 else a) * ((signD j k:ℂ)+(signD j i:ℂ)) := by
    rw [signDiag,mul_diagonal,mul_right_comm,← mul_add]
    by_cases n : i=k
    · simp [n,hd]
    by_cases g : signD j i = signD j k
    · simp [n,hn i k n g]
    have h : signD j k = -signD j i := by
      fin_cases j <;> fin_cases i <;> fin_cases k <;> norm_num [signD] at *
    simp [h]
  have total : (∑ k, (if i=k then 0 else a) * ((signD j k:ℂ)+(signD j i:ℂ))) =
      2*a*(signD j i:ℂ) := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four,signD] <;> ring
  simp_rw [← term] at total
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Matrix.mul_apply,← Matrix.mul_apply,
      hs,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at total
  linear_combination total

private theorem balanced (i l k : Fin 4) (ne : i ≠ l) (h : signD j i = signD j l)
    (x : k ≠ i) (y : k ≠ l) : signD j k = -signD j i := by
  fin_cases j <;> fin_cases i <;> fin_cases l <;> fin_cases k <;>
    norm_num [signD] at *

private theorem cancel_off (hd : ∀ i,H i i = 0)
    (hs : H*H=r • (1:Sq)) (i l : Fin 4) (n : i ≠ l) (h : signD j i = signD j l) :
    (H * signDiag j * H) i l = 0 := by
  have term (k : Fin 4) : (H * signDiag j) i k * H k l =
      -(signD j i:ℂ) * (H i k * H k l) := by
    rw [signDiag,mul_diagonal]
    by_cases x : k=i
    · simp [x,hd]
    by_cases y : k=l
    · simp [y,hd]
    rw [balanced j i l k n h x y,Complex.ofReal_neg]
    ring
  rw [Matrix.mul_apply]
  simp_rw [term]
  rw [← Finset.mul_sum,← Matrix.mul_apply,hs]
  simp [n]

private theorem sandwich (hd : ∀ i,H i i = 0)
    (hs : H*H=r • (1:Sq)) (hn : ∀ i k, i ≠ k → signD j i = signD j k → H i k * H k i = a) :
    signDiag j * (H * signDiag j * H) + (H * signDiag j * H) * signDiag j =
      (2*(2*a-r)) • (1:Sq) := by
  ext i l : 2
  have p : (signD j i:ℂ) * signD j i = 1 := by
    fin_cases j <;> fin_cases i <;> norm_num [signD]
  rw [Matrix.add_apply]
  change (Matrix.diagonal (fun i => (signD j i:ℂ)) * (H*signDiag j*H)) i l +
    ((H*signDiag j*H)*Matrix.diagonal (fun i => (signD j i:ℂ))) i l = _
  rw [diagonal_mul,mul_diagonal]
  by_cases e : i=l
  · subst l
    rw [weighted_diagonal j hd hs hn]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul]
    linear_combination (2*(2*a-r))*p
  · simp only [Matrix.smul_apply,Matrix.one_apply_ne e,smul_eq_mul,mul_zero]
    by_cases g : signD j i = signD j l
    · rw [cancel_off j hd hs i l e g];ring
    · have s : signD j l = -signD j i := by
        fin_cases j <;> fin_cases i <;> fin_cases l <;> norm_num [signD] at *
      rw [s,Complex.ofReal_neg]
      ring

private theorem centered_invol (H : Sq) :
    invol (H+(1/4:ℂ) • (1:Sq)) j =
      (1/2:ℂ) • signDiag j + signDiag j*H - H*signDiag j := by
  unfold invol
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  abel

private theorem square_center (hd : ∀ i,H i i = 0)
    (hs : H*H=r • (1:Sq))
    (hn : ∀ i k, i ≠ k → signD j i = signD j k → H i k * H k i = a) :
    let K := invol (H+(1/4:ℂ) • (1:Sq)) j
    K*K = (1/4+4*a-4*r) • (1:Sq) := by
  intro K
  have eq := sandwich j hd hs hn
  simp only [Matrix.mul_assoc] at eq
  have d (B : Sq) : signDiag j * (signDiag j * B) = B := by
    rw [← Matrix.mul_assoc,diag_square,Matrix.one_mul]
  have h : H*(H*signDiag j) = r • signDiag j := by
    rw [← Matrix.mul_assoc,hs,Matrix.smul_mul,Matrix.one_mul]
  unfold K
  rw [centered_invol]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc,smul_add,smul_sub,smul_smul,diag_square,d,h,hs,Matrix.mul_one]
  calc
    _ = signDiag j*(H*(signDiag j*H)) + H*(signDiag j*(H*signDiag j))
        + ((1/2:ℂ)*(1/2)) • (1:Sq) - r • (1:Sq) - r • (1:Sq) := by abel
    _ = _ := by rw [eq,← add_smul,← sub_smul,← sub_smul];congr 1;ring

private theorem product_center (hs : H*H=r • (1:Sq)) :
    (H+(1/4:ℂ) • (1:Sq)) * invol (H+(1/4:ℂ) • (1:Sq)) j =
      (1/4:ℂ) • (H*signDiag j) + (1/4:ℂ) • (signDiag j*H) +
      H*signDiag j*H + (1/8-r) • signDiag j := by
  rw [centered_invol]
  have h : H*(H*signDiag j) = r • signDiag j := by
    rw [← Matrix.mul_assoc,hs,Matrix.smul_mul,Matrix.one_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc,smul_add,smul_smul,h,Matrix.one_mul]
  rw [show (1/2:ℂ)=1/4+1/4 by norm_num,add_smul,show (1/4+1/4:ℂ)*(1/4)=1/8 by norm_num,
    sub_smul]
  abel

variable {ι : Type} [Fintype ι] {W : Matrix ι (Fin 4) ℂ} {V : unitary Sq}
    {e β : ℝ}

/-- The unnormalized decoder on label space, with one paired bias.
The signed measurement may have any positive bias magnitude allowed
by the paired frame law, and the polynomial identities extend to zero. -/
theorem invol_formula_bias (w : WeightedFour W)
    (hg : Wᴴ*W=spectralMat V (spec e 0 0)) (j : Fin 3)
    (hw : ∀ i l, i ≠ l → signD j i = signD j l →
      16*Complex.normSq ((Wᴴ*W) i l) = β^2-4*(1-e)*e) :
    let G := Wᴴ*W
    let K := invol G j
    Kᴴ*G = G*K ∧ K*K = (((β/2)^2:ℝ):ℂ) • (1 : Sq) ∧
    ∀ i, (G*K) i i = ((β^2 * signD j i/8:ℝ):ℂ) := by
  intro G K
  let H := G - (1/4:ℂ) • (1:Sq)
  let r : ℂ := (((1-2*e)^2/16:ℝ):ℂ)
  let a : ℂ := (((β^2-4*(1-e)*e)/16:ℝ):ℂ)
  have h : G = H + (1/4:ℂ) • (1:Sq) := (sub_add_cancel G _).symm
  have hs : H*H=r • (1:Sq) := centered_square hg
  have gh : Gᴴ = G := (posSemidef_conjTranspose_mul_self W).isHermitian.eq
  have hh : Hᴴ = H := by
    unfold H
    simp [gh]
  have hd (i) : H i i = 0 := by
    simp [H,G,diag_weighted.mp w]
  have hn (i l) (n : i ≠ l) (g : signD j i = signD j l) : H i l * H l i = a := by
    have z : H l i = star (H i l) := by rw [← conjTranspose_apply,hh]
    rw [z,Complex.star_def,Complex.mul_conj,show H i l = (Wᴴ*W) i l by simp [H,G,n]]
    apply Complex.ofReal_injective.eq_iff.mpr
    linarith only [hw i l n g]
  have product : G*K = (1/4:ℂ) • (H*signDiag j) + (1/4:ℂ) • (signDiag j*H) +
      H*signDiag j*H + (1/8-r) • signDiag j := by
    unfold K
    rw [h,product_center j hs]
  refine ⟨?_,?_,?_⟩
  · have t : (G*K)ᴴ=G*K := by
      rw [product]
      simp only [conjTranspose_add,conjTranspose_smul,conjTranspose_mul,diag_herm,
        hh,Matrix.mul_assoc,r]
      simp only [star_sub,star_div₀,star_one,star_ofNat,Complex.star_def,Complex.conj_ofReal]
      abel
    rwa [conjTranspose_mul,gh] at t
  · unfold K
    rw [h,square_center j hd hs hn]
    congr 1
    unfold r a
    push_cast
    ring
  · intro i
    rw [product,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
      weighted_diagonal j hd hs hn]
    simp [signDiag,hd,r,a]
    ring

theorem invol_formula (w : WeightedFour W) (hg : Wᴴ*W=spectralMat V (spec e 0 0))
    (lo : 0 ≤ e) (hi : e < 1/2) (hw : ∀ i l, i≠l →
      16*Complex.normSq ((Wᴴ*W) i l)=(1-2*e)^2/3) (j : Fin 3) :
    let G := Wᴴ*W
    let K := invol G j
    Kᴴ*G = G*K ∧ K*K = (((C e/2)^2:ℝ):ℂ) • (1 : Sq) ∧
    ∀ i, (G*K) i i = (((C e)^2 * signD j i/8:ℝ):ℂ) := by
  apply invol_formula_bias w hg j
  intro i l n _
  rw [hw i l n,C_sq lo hi.le,S]
  ring

end
end Birrell.Decode.Classify
