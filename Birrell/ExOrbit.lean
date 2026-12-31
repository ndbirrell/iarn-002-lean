module

public import Birrell.ExLocal

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Sq" => M 4 4

/-- A measurement written in label space. A zero effect is specified
before taking any convex combinations. -/
structure Split (H : Sq) (m : Fin 4) (Y : Fin 4 → Sq) : Prop where
  pos : ∀ i, (Y i).PosSemidef
  sum : ∑ i,Y i=H
  zero : Y m=0

def diagLoss (Y : Fin 4 → Sq) := ∑ i,(Y i i i).re

def pieces (A : Sq) (D : Fin 4 → Sq) (i : Fin 4) :=
  ((2:ℂ) • A)ᴴ * D i * ((2:ℂ) • A)

theorem measurement_split (z : Data) (hz : z ∈ feasible) (m : Fin 4) (hm : z.2.2 m=0) :
    Split (fullGram z.1) m (pieces z.1 z.2.2) ∧ diagLoss (pieces z.1 z.2.2) = loss z := by
  let A := z.1
  let D := z.2.2
  refine ⟨⟨fun i => (hz.2.2.1 i).conjTranspose_mul_mul_same _,?_,?_⟩,?_⟩
  · simp only [pieces,← Matrix.sum_mul,← Matrix.mul_sum,hz.2.2.2.1,Matrix.mul_one]
    simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,fullGram]
    norm_num
  · simp [pieces,hm]
  · unfold diagLoss loss matchLoss
    apply Finset.sum_congr rfl
    intro i _
    have eq : (D i*letters4 A i).trace = 4*(Aᴴ*D i*A) i i := by
      rw [letters4,Matrix.mul_smul,trace_smul,smul_eq_mul,Matrix.mul_assoc]
      congr 1
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,colOuter,of_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    change (pieces A D i i i).re = (D i*letters4 A i).trace.re
    rw [eq]
    simp only [pieces,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    norm_num

/-- The same change of phases is used for every effect. -/
def gauge (e : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ) (H : Sq) :=
  (Matrix.diagonal u)ᴴ * H.submatrix e e * Matrix.diagonal u

theorem Split.gauge_change {H : Sq} {m : Fin 4} {Y : Fin 4 → Sq} (h : Split H m Y)
    (e : Equiv.Perm (Fin 4)) (he : e 3=m)
    (u : Fin 4 → ℂ) (hu : ∀ i,star (u i)*u i=1) :
    ∃ Z, Split (gauge e u H) 3 Z ∧ diagLoss Z = diagLoss Y := by
  let Z := fun i => gauge e u (Y (e i))
  have entry (G : Sq) (i j) : gauge e u G i j = star (u i)*G (e i) (e j)*u j := by
    simp [gauge]
  refine ⟨Z,⟨fun i => ((h.pos (e i)).submatrix e).conjTranspose_mul_mul_same _,?_,?_⟩,?_⟩
  · ext i j : 2
    rw [Matrix.sum_apply]
    simp only [Z,entry,← Finset.sum_mul,← Finset.mul_sum]
    have y : ∑ k,Y (e k)=H := (Equiv.sum_comp e Y).trans h.sum
    rw [← Matrix.sum_apply,y]
  · simp [Z,he,h.zero,gauge]
  · unfold diagLoss
    rw [← Equiv.sum_comp e (fun i => (Y i i i).re)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show Z i = gauge e u (Y (e i)) from rfl,entry,mul_right_comm,hu,one_mul]

def rot (H : Sq) := H.submatrix cycle cycle
def orbit (H : Sq) := (1/3:ℂ) • (H + rot H + rot (rot H))

theorem rot3 (H : Sq) : rot (rot (rot H)) = H := by
  have r (i) : cycle (cycle (cycle i))=i := by fin_cases i <;> rfl
  ext i j : 2
  simp [rot,r]

theorem orbit_cyclic (H : Sq) : cyclic (orbit H) := by
  have eq : rot (orbit H) = orbit H := by
    change (1/3:ℂ) • (rot H + rot (rot H) + rot (rot (rot H))) = _
    rw [rot3,orbit]
    congr 1
    abel
  exact fun i j => congrArg (fun G : Sq => G i j) eq

theorem Split.rotate {H : Sq} {Y : Fin 4 → Sq} (h : Split H 3 Y) :
    Split (rot H) 3 (fun i => rot (Y (cycle i))) ∧
    diagLoss (fun i => rot (Y (cycle i))) = diagLoss Y := by
  refine ⟨⟨fun i => (h.pos _).submatrix cycle,?_,?_⟩,?_⟩
  · rw [← h.sum]
    rw [Fin.sum_univ_four,Fin.sum_univ_four]
    ext a b : 2
    simp only [rot,Matrix.add_apply,submatrix_apply,show cycle 0=1 from rfl,show cycle 1=2 from rfl,
      show cycle 2=0 from rfl,show cycle 3=3 from rfl]
    abel
  · change rot (Y 3)=0
    rw [h.zero];rfl
  · simp [diagLoss,rot,Fin.sum_univ_succ,cycle];ring

theorem Split.average {H : Sq} {Y : Fin 4 → Sq} (h : Split H 3 Y) :
    ∃ Z, Split (orbit H) 3 Z ∧ diagLoss Z = diagLoss Y := by
  obtain ⟨h₁,l₁⟩ := h.rotate
  obtain ⟨h₂,l₂⟩ := h₁.rotate
  let Y₁ := fun i => rot (Y (cycle i))
  let Y₂ := fun i => rot (Y₁ (cycle i))
  let Z := fun i => (1/3:ℂ) • (Y i+Y₁ i+Y₂ i)
  refine ⟨Z,⟨fun i => ?_,?_,?_⟩,?_⟩
  · exact (((h.pos i).add (h₁.pos i)).add (h₂.pos i)).smul
      (show (0:ℂ) ≤ 1/3 by rw [Complex.nonneg_iff]; norm_num)
  · have a : ∑ i,Y₁ i=rot H := h₁.sum
    have b : ∑ i,Y₂ i=rot (rot H) := h₂.sum
    simp only [Z,← Finset.smul_sum,Finset.sum_add_distrib,h.sum,a,b,orbit]
  · have a : Y₁ 3=0 := h₁.zero
    have b : Y₂ 3=0 := h₂.zero
    simp [Z,h.zero,a,b]
  · have e : diagLoss Z = (diagLoss Y + diagLoss Y₁ + diagLoss Y₂)/3 := by
      unfold diagLoss
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp [Z];ring
    rw [e,show diagLoss Y₂ = diagLoss Y₁ from l₂,show diagLoss Y₁ = diagLoss Y from l₁]
    ring

/-- Conversely on the full-rank neighborhood, every positive split
is a physical exclusion measurement on the given letters. -/
theorem Split.realize {A : Sq} {m : Fin 4} {Y : Fin 4 → Sq}
    (h : Split (fullGram A) m Y) (hu : IsUnit ((2:ℂ) • A).det) :
    ∃ D, NullExclusion D ∧ D m=0 ∧ pieces A D = Y := by
  let X := (2:ℂ) • A
  have lr : X⁻¹*X=1 := Matrix.nonsing_inv_mul X hu
  have rl : X*X⁻¹=1 := Matrix.mul_nonsing_inv X hu
  have g : fullGram A = Xᴴ*X := by
    simp only [X,fullGram,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    norm_num
  let D := fun i => (X⁻¹)ᴴ*Y i*X⁻¹
  have m0 : D m=0 := by simp [D,h.zero]
  refine ⟨D,⟨fun i => (h.pos i).conjTranspose_mul_mul_same _,?_,m,m0⟩,m0,?_⟩
  · simp only [D,← Matrix.sum_mul,← Matrix.mul_sum,h.sum,g,Matrix.mul_assoc,rl,Matrix.mul_one]
    rw [← conjTranspose_mul,rl,conjTranspose_one]
  · funext i
    change Xᴴ*((X⁻¹)ᴴ*Y i*X⁻¹)*X=Y i
    simp only [Matrix.mul_assoc,lr,Matrix.mul_one]
    rw [← Matrix.mul_assoc,← conjTranspose_mul,lr,conjTranspose_one,Matrix.one_mul]

/-- Local reduction to a binary comparison and a cyclic comparison.
The binary part is allowed to depend on the slope and the weights.
The averaging step retains all three exclusion labels and their total loss. -/
theorem support_from_orbit {e γ V s τ : ℝ} {z : Data} (hz : z ∈ feasible)
    (F : Sq → ℝ) (U : Set Sq)
    (place : ∀ m, z.2.2 m = 0 →
      ∃ (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ), p 3=m ∧ (∀ i,star (u i)*u i=1) ∧
        gauge p u (fullGram z.1) ∈ U ∧
        pureScore z.1 z.2.1 - s*charge J (letters4 z.1) τ m ≤ F (gauge p u (fullGram z.1)))
    (average : ∀ H ∈ U, orbit H ∈ U ∧ F H ≤ F (orbit H))
    (onCycle : ∀ H ∈ U, cyclic H → ∀ Y, Split H 3 Y →
      F H - γ*diagLoss Y ≤ V-s*e) :
    supports e γ V s τ z := by
  intro m hm
  obtain ⟨p,u,hp,hu,sub,b⟩ := place m hm
  obtain ⟨d,h⟩ := measurement_split z hz m hm
  obtain ⟨Y,t,eq⟩ := d.gauge_change p hp u hu
  obtain ⟨Z,v,l⟩ := t.average
  obtain ⟨o,c⟩ := average _ sub
  have r := onCycle _ o (orbit_cyclic _) Z v
  rw [l,eq,h] at r
  linarith

/-- Jensen's step follows from concavity of the binary supporting
functional on the neighborhood and invariance under the three-cycle. -/
theorem orbit_of_concavity {U : Set Sq} {F : Sq → ℝ}
    (rotU : ∀ H ∈ U, rot H ∈ U) (rotF : ∀ H ∈ U, F (rot H)=F H)
    (cf : ConcaveOn ℝ U F) (H : Sq) (h : H ∈ U) :
    orbit H ∈ U ∧ F H ≤ F (orbit H) := by
  have r := rotU _ h
  have t := rotU _ r
  have b : (0:ℝ) ≤ 1/2 := by norm_num
  have a : (0:ℝ) ≤ 1/3 := by norm_num
  have c : (0:ℝ) ≤ 2/3 := by norm_num
  have v := cf.1 h r b b (by norm_num)
  have m := cf.1 v t c a (by norm_num)
  have q := cf.2 h r b b (by norm_num)
  have k := cf.2 v t c a (by norm_num)
  have id : (2/3:ℝ) • ((1/2:ℝ) • H + (1/2:ℝ) • rot H) + (1/3:ℝ) • rot (rot H) = orbit H := by
    ext i j : 2
    simp [orbit,Complex.real_smul]
    ring
  rw [id] at m k
  rw [rotF _ h] at q
  rw [rotF _ r,rotF _ h] at k
  simp only [smul_eq_mul] at q k
  exact ⟨m,by linarith⟩

end
end Birrell.Decode
