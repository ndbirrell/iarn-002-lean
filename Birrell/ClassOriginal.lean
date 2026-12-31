module

public import Birrell.ClassSpectrum
public import Birrell.ClassTuple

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

omit [Fintype ι] [DecidableEq ι] in
theorem tensor_mean (f : ∀ i, withPrior ρ i = pureLetters A i) :
    meanState ρ = A*Aᴴ := by
  rw [← pure_mean,← funext f]
  simp only [meanState,withPrior,Finset.smul_sum]

theorem spectrum_moments {H : Mat} (lo : 0 ≤ e) (hp : IsStarProjection P) (hr : P.rank=2)
    (s : PhysicalSpectrum e P H) :
    H*P = (((1-e)/2:ℝ):ℂ) • P ∧ (H*H).trace.re = ((1-e)^2+e^2)/2 := by
  obtain ⟨Q,hq,pq,_,rq,rfl⟩ := s
  have qp := congrArg Matrix.conjTranspose pq
  rw [conjTranspose_mul,show Pᴴ=P from hp.isSelfAdjoint,
    show Qᴴ=Q from hq.isSelfAdjoint,conjTranspose_zero] at qp
  have p : P*P=P := hp.isIdempotentElem
  have q : Q*Q=Q := hq.isIdempotentElem
  have tr := projection_rank_trace hp
  rw [hr] at tr
  constructor
  · rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,p,qp,smul_zero,add_zero]
  · simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,p,q,pq,qp,
      smul_zero,add_zero,zero_add,trace_add,trace_smul,smul_eq_mul,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,tr,projection_rank_trace hq]
    rcases eq_or_ne e 0 with z|nz
    · rw [z];norm_num
    · rw [rq (lt_of_le_of_ne lo (Ne.symm nz))]
      push_cast;ring

theorem paired_of_physical (lo : 0 ≤ e) (lt : e < 1/2) (hp : IsStarProjection P)
    (hr : P.rank=2) (a : WeightedFour A) (s : PhysicalSpectrum e P (A*Aᴴ)) : Paired e P A := by
  obtain ⟨top,m⟩ := spectrum_moments lo hp hr s
  obtain ⟨q,x,y,V,ho,g⟩ := gram_spectrum a
  obtain ⟨T,t,f,_⟩ := transport ho.nn g
  have q1 := (plane_bound ho t hp hr.le f).1.trans_eq (cost_of_top hp hr top)
  have tr : (A*Aᴴ*(A*Aᴴ)).trace = (Aᴴ*A*(Aᴴ*A)).trace := by
    rw [Matrix.mul_assoc A Aᴴ,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [tr,g,spectral_mul,spectral_trace,Complex.ofReal_re,Fin.sum_univ_four] at m
  simp [spec] at m
  have r : q=e := by
    by_contra ne
    nlinarith only [m,mul_pos (sub_pos.mpr (lt_of_le_of_ne q1 ne))
      (show 0 < 1-e-q by linarith),sq_nonneg x,sq_nonneg y]
  subst q
  have xx : x=0 := by nlinarith [sq_nonneg y]
  have yy : y=0 := by nlinarith [sq_nonneg x]
  rw [xx,yy] at g
  exact ⟨a,⟨V,g⟩,top⟩

/-- Equality in physical coordinates, with the readout condition applied
to the original density operators and no auxiliary purification. -/
def Conditions (e : ℝ) (b : Fin 3 → ℝ) (ρ : Fin 4 → Mat) (P : Mat) (O : Fin 3 → Mat) :=
  (∀ i, (ρ i).rank = 1) ∧ PhysicalSpectrum e P (meanState ρ) ∧
    Best ρ O ∧ response (withPrior ρ) O = b

theorem seed_iff (lo : 0 ≤ e) (lt : e < 1/2) (hd : ∀ i, Density (ρ i))
    (hp : IsStarProjection P) (hr : P.rank=2) :
    SphereSeed e u ρ P O ↔ Conditions e u ρ P O := by
  constructor
  · rintro ⟨⟨W,f,p⟩,h⟩
    refine ⟨(tuple_iff hd).mpr ⟨W,p.1,f⟩,?_,h⟩
    rw [tensor_mean f];exact physical_spectrum lo lt hp hr p
  · rintro ⟨a,b,h⟩
    obtain ⟨W,w,f⟩ := (tuple_iff hd).mp a
    rw [tensor_mean f] at b
    exact ⟨⟨W,f,paired_of_physical lo lt hp hr w b⟩,h⟩

theorem populations (lo : 0 ≤ e) (lt : e < 1/2) (hp : IsStarProjection P)
    (hr : P.rank=2) (s : SphereSeed e u ρ P O) :
    (∀ i, 1-(P*ρ i).trace.re = e) ∧
    ∀ Q : Mat, IsStarProjection Q → Q.rank ≤ 2 →
      e ≤ paperCost Q ρ ∧ (paperCost Q ρ=e ↔ Q=P) := by
  obtain ⟨⟨W,f,p⟩,_⟩ := s
  obtain ⟨a,b⟩ := unique_plane lo lt hp hr p
  constructor
  · intro i
    have z := congrArg Complex.re (column_response W P i)
    rw [← Matrix.mul_assoc, a, ← f,withPrior,Matrix.mul_smul,trace_smul] at z
    norm_num [Complex.mul_re,Complex.div_re] at z
    linarith
  · intro Q q r
    rw [paper_cost_eq,tensor_mean f]
    exact b Q q r

end
end Birrell.Decode.Classify
