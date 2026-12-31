module

public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Mat" => M 4 4
set_option maxHeartbeats 2500000

private abbrev Eight := Fin 4 ⊕ Fin 4
private def stack (A B : Mat) : Matrix Eight (Fin 4) ℂ := of (Sum.elim A B)

private theorem sum_gram (A B : Mat) :
    (stack A B)ᴴ * stack A B = Aᴴ*A+Bᴴ*B := by
  ext i j : 2
  simp [stack,Matrix.mul_apply,Fintype.sum_sum_type]
  rfl

private theorem sum_obs {P Q : Mat} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (p : P*P=1) (q : Q*Q=1) :
    BinaryObservable (fromBlocks P (0:Mat) (0:Mat) Q) := by
  apply reflection_observable
  · simp [Matrix.IsHermitian,fromBlocks_conjTranspose,hp.eq,hq.eq]
  · rw [fromBlocks_multiply]
    simp [p,q,fromBlocks_one]

private theorem sum_pair (P Q A B : Mat) (i : Fin 4) :
    (fromBlocks P (0:Mat) (0:Mat) Q * pureLetters (stack A B) i).trace =
    (P*colOuter A A i).trace + (Q*colOuter B B i).trace := by
  simp [Matrix.trace,Matrix.mul_apply,stack,pureLetters,colOuter,Fintype.sum_sum_type]
  rfl

private def times (a : ℝ) (A : Mat) : Mat := (Real.sqrt a:ℂ) • A

private theorem times_pair {a : ℝ} (ha : 0 ≤ a) (A : Mat) (i : Fin 4) :
    colOuter (times a A) (times a A) i = (a:ℂ) • colOuter A A i := by
  have h : (Real.sqrt a : ℂ)^2 = a := by exact_mod_cast Real.sq_sqrt ha
  ext j k : 2
  simp [times,colOuter]
  linear_combination A j i * (starRingEnd ℂ) (A k i) * h

private theorem stacked_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A B P Q : Mat) (j : Fin 3) :
    (fromBlocks P (0:Mat) (0:Mat) Q *
       walsh (pureLetters (stack (times a A) (times b B))) j).trace.re =
    a*(P * walsh (colOuter A A) j).trace.re+b*(Q * walsh (colOuter B B) j).trace.re := by
  fin_cases j <;>
    simp [walsh, Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub,sum_pair,
      times_pair ha,times_pair hb,trace_smul,Complex.mul_re] <;> ring

private theorem times_gram {a : ℝ} (ha : 0 ≤ a) (A : Mat) :
    (times a A)ᴴ * times a A = a • (Aᴴ*A) := by
  have h : (Real.sqrt a : ℂ)^2 = a := by exact_mod_cast Real.sq_sqrt ha
  rw [times,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp [← sq,h]

private theorem stacked_bound (A B : Mat) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : Fin 3) :
    a*bias A j+b*bias B j ≤ beta (a • (Aᴴ * A)+b • (Bᴴ * B)) j := by
  let C := stack (times a A) (times b B)
  have h : Cᴴ * C = a • (Aᴴ*A)+b • (Bᴴ*B) := by
    rw [show C = stack _ _ from rfl,sum_gram,times_gram ha,times_gram hb]
  have ps := posSemidef_conjTranspose_mul_self C
  have g := spectral_rep ps.1
  obtain ⟨T,ht,f,_⟩ := transport ps.eigenvalues_nonneg g
  let D := CFC.sqrt (Cᴴ * C)
  have e : Dᴴ * D = Cᴴ*C := sqrt_gram ps
  obtain ⟨_,ht',m,n⟩ := transport ps.eigenvalues_nonneg (e.trans g)
  obtain ⟨P,hp⟩ := column_sign A j
  obtain ⟨Q,hq⟩ := column_sign B j
  have r := cmp_bound (sum_obs hp.herm hq.herm hp.involution hq.involution) ht (frame ps.1.eigenvectorUnitary ps.1.eigenvalues) j
  rw [f] at r
  rw [← h,beta,← same_bias ht' m n]
  have s := (le_abs_self _).trans r
  unfold C at s
  rw [stacked_pair ha hb,hp.optimal,hq.optimal] at s
  exact s

/-- Independent readouts in two orthogonal summands can be compressed
back to the support of their combined Gram matrix. -/
theorem raw_concave (X Y : Mat) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b=1) :
    a*rawScore (fullGram X)+b*rawScore (fullGram Y) ≤
      rawScore (a • fullGram X + b • fullGram Y) := by
  have e : priorGram (a • fullGram X + b • fullGram Y) =
      a • (Xᴴ*X)+b • (Yᴴ*Y) := by
    rw [priorGram,smul_add,smul_comm (1/4:ℂ) a,smul_comm (1/4:ℂ) b,
      fullGram,fullGram,smul_smul,smul_smul]
    norm_num
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => stacked_bound X Y ha hb j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  rw [raw_as_bias,raw_as_bias,rawScore,e]
  linarith

theorem binary_mix {X Y : Mat} {p q : Triple}
    (g : fullGram X = gram3 p) (f : fullGram Y = gram3 q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b=1) :
    a*score3 p+b*score3 q ≤ score3 (a • p+b • q) := by
  have h := raw_concave X Y ha hb ht
  rw [g,f] at h
  have e : replicate3 (a • p+b • q) = a • replicate3 p+b • replicate3 q := rfl
  simp only [score3,gram3,e,chart_affine _ _ ht]
  exact h

private def flip4 : Fin 4 → ℂ := ![1,1,1,-1]

private theorem flip_one (i) : star (flip4 i)*flip4 i=1 := by
  fin_cases i <;> simp [flip4]

private theorem flipped (B V U : ℝ) :
    gauge (Equiv.refl _) flip4 (gram3 (point B V U)) = gram3 (point B V (-U)) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [gauge,flip4,gram3,chart,replicate3,point,neg_div]

theorem binary_mono {B V U u : ℝ} {W : M 4 4}
    (g : fullGram W = gram3 (point B V U)) (lo : 0 ≤ u) (hi : u ≤ U) :
    score3 (point B V U) ≤ score3 (point B V u) := by
  rcases hi.eq_or_lt with rfl|lt
  · exact le_rfl
  have hu := lo.trans_lt lt
  let a := (U+u)/(2*U)
  let b := (U-u)/(2*U)
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hi) (by positivity)
  have ht : a+b=1 := by unfold a b; field_simp; ring
  have h : fullGram (relabel (Equiv.refl _) flip4 W) = gram3 (point B V (-U)) := by
    rw [relabel_gram,g,flipped]
  have ps : (gram3 (point B V U)).PosSemidef := by
    rw [← g,fullGram]
    exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num [Complex.nonneg_iff])
  have e : score3 (point B V (-U)) = score3 (point B V U) := by
    rw [score3,score3,← flipped,raw_gauge ps _ _ flip_one]
  have z := binary_mix g h ha hb ht
  have r : a • point B V U + b • point B V (-U) = point B V u := by
    ext <;> simp [point] <;> unfold a b <;> field_simp <;> ring
  rw [e,r,← add_mul,ht,one_mul] at z
  exact z

end
end Birrell.Decode.Cross

