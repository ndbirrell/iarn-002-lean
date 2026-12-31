module
public import Birrell.DecodeTheorem
public import Birrell.DecodeLemma
public import Birrell.ExFrames
public import Birrell.DecodeAttain
public import Birrell.ClassSigns
public import Birrell.ClassResults
public import Birrell.ClassResponses
public import Birrell.ClassEndpoint
public import Birrell.ClassCyc
public import Birrell.AttMaximum
public import Birrell.StabSharp
public import Birrell.StabIntegral
public import Birrell.CubicStatement
public import Birrell.Gap351
public import Birrell.CycResults
public import Birrell.AvgHull
public import Birrell.CurvLocal
public import Birrell.AnalyticResults

@[expose] public section
/- IARN-002. The four strings (+++), (+--), (-+-), (--+) are equiprobable.
Population outside a common rank-two plane is charged. The dimension,
plane, states and readouts may all depend on a shared classical seed. -/
set_option autoImplicit false
noncomputable section
namespace QubitLeakage
open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def state {n : ℕ} (A : Mat n) := A.PosSemidef ∧ A.trace = 1
def binary {n : ℕ} (A : Mat n) := A.IsHermitian ∧ ‖A‖ ≤ 1
def leakage {n : ℕ} (P : Mat n) (ρ : Fin 4 → Mat n) : ℝ :=
  1 - (P * (∑ i, ρ i)).trace.re / 4
def signedBias {n : ℕ} (ρ : Fin 4 → Mat n) (O : Fin 3 → Mat n) (j : Fin 3) : ℝ :=
  let a := fun i => (1/4 : ℂ) • ρ i
  let contrasts := ![a 0 + a 1 - (a 2 + a 3),
                     a 0 - a 1 + (a 2 - a 3),
                     a 0 - a 1 - (a 2 - a 3)]
  (O j * contrasts j).trace.re

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {e : ℝ}

theorem ceilings (he : 0 ≤ e) (hu : e ≤ 1/2)
    (ρ : ∀ w, Fin 4 → Mat (d w)) (P : ∀ w, Mat (d w)) (O : ∀ w, Fin 3 → Mat (d w))
    (physical : ∀ᵐ w ∂μ, (∀ i, state (ρ w i)) ∧ IsStarProjection (P w) ∧
      (P w).rank = 2 ∧ ∀ j, binary (O w j))
    (integrable : ∀ j, Integrable (fun w => signedBias (ρ w) (O w) j) μ)
    (cost : Integrable (fun w => leakage (P w) (ρ w)) μ)
    (budget : (∫ w, leakage (P w) (ρ w) ∂μ) ≤ e ∨
      ∀ᵐ w ∂μ, ∀ i, 1-(P w * ρ w i).trace.re ≤ e) :
    let b := fun j => ∫ w, signedBias (ρ w) (O w) j ∂μ
    (∑ j, (b j)^2) ≤ 1 + 8*e*(1-e) ∧
    (∑ j, b j)/3 ≤ Real.sqrt ((1 + 8*e*(1-e))/3) := by
  have h := Birrell.Decode.theorem1 (μ := μ) (d := d) he hu ρ P O physical integrable cost budget
  exact ⟨h.1, h.2.1⟩

theorem simultaneous (he : 0 ≤ e) (hu : e ≤ 1/2) :
    ∃ (ρ : Fin 4 → Mat 4) (P : Mat 4) (O : Fin 3 → Mat 4),
      (∀ i, state (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ i, 1 - (P * ρ i).trace.re = e) ∧ (∀ j, binary (O j)) ∧
      (∑ j, (signedBias ρ O j)^2) = 1 + 8*e*(1-e) ∧
      (∑ j, signedBias ρ O j)/3 = Real.sqrt ((1 + 8*e*(1-e))/3) := by
  exact Birrell.Decode.theorem1_attained he hu

end QubitLeakage
end

set_option maxHeartbeats 3500000
/- Solution interface. Every target has a proof. The two introductory targets are written in physical notation.
Challenge.lean states the claims using only Mathlib. This file imports
the proof library and proves the same formal claims. The proof modules never
import Challenge.lean. Check the definitions and quantifiers separately. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Birrell.Decode (Ordered Budget Count)
namespace LeakageSpec
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def walsh {α : Type*} [AddCommGroup α] (Z : Fin 4 → α) : Fin 3 → α :=
  ![Z 0 + Z 1 - (Z 2 + Z 3), Z 0 - Z 1 + (Z 2 - Z 3), Z 0 - Z 1 - (Z 2 - Z 3)]

def colOuter {m n : ℕ} (U : M m 4) (V : M n 4) (i : Fin 4) : M m n :=
  of fun a b => U a i * star (V b i)

def BinaryObservable (O : Mat) : Prop := O.IsHermitian ∧ ‖O‖ ≤ 1

def traceNorm (A : Mat) : ℝ := (CFC.abs A).trace.re

def spectralMat (V : unitary Mat) (d : ι → ℝ) : Mat :=
  (V : Mat) * Matrix.diagonal (fun i => (d i : ℂ)) * (V : Mat)ᴴ

def Density (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def withPrior (ρ : Fin 4 → Matrix ι ι ℂ) (i : Fin 4) : Matrix ι ι ℂ :=
  (1/4 : ℂ) • ρ i

def meanState (ρ : Fin 4 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1/4 : ℂ) • ∑ i, ρ i

def paperCost (P : Matrix ι ι ℂ) (ρ : Fin 4 → Matrix ι ι ℂ) : ℝ :=
  1 - (P * (∑ i, ρ i)).trace.re / 4

def WeightedFour (A : Matrix ι (Fin 4) ℂ) : Prop :=
  ∀ i, (∑ a, Complex.normSq (A a i)) = 1/4

def pureLetters (A : Matrix ι (Fin 4) ℂ) (i : Fin 4) : Matrix ι ι ℂ :=
  of fun a c => A a i * star (A c i)

def letters4 (A : M 4 4) (i : Fin 4) : M 4 4 := (4 : ℂ) • colOuter A A i

def matchLoss (ρ D : Fin 4 → Mat) : ℝ :=
  ∑ i, (D i * ρ i).trace.re

def NullExclusion (D : Fin 4 → Mat) : Prop :=
  (∀ i, (D i).PosSemidef) ∧ ∑ i, D i = 1 ∧ ∃ i, D i = 0

end LeakageSpec

namespace LeakageSpec.Decode

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def response (Z : Fin 4 → Mat) (O : Fin 3 → Mat) (j : Fin 3) :=
  (O j * walsh Z j).trace.re

def S (e : ℝ) := 1 + 8*e*(1-e)

def C (e : ℝ) := Real.sqrt (S e / 3)

def R (e : ℝ) := (1 + C e)/2

def spec (q a b : ℝ) : Fin 4 → ℝ :=
  ![((1-q)+a)/2,((1-q)-a)/2,(q+b)/2,(q-b)/2]

def signD (j : Fin 3) : Fin 4 → ℝ :=
  ![![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]] j

def bias (A : M 4 4) (j : Fin 3) := traceNorm (walsh (colOuter A A) j)

def overlap (A : M 4 4) (i l : Fin 4) := 16 * Complex.normSq ((Aᴴ*A) i l)

section
variable {Ω : Type} [MeasurableSpace Ω]

def avg (μ : Measure Ω) (v : Ω → Fin 3 → ℝ) (j : Fin 3) := ∫ w, v w j ∂μ

end

def beta (G : M 4 4) := bias (CFC.sqrt G)

theorem lemma1 {G : M 4 4} (hg : G.PosSemidef) (hn : ∀ i, G i i = 1/4) :
    ∃ (q a b : ℝ) (V : unitary (M 4 4)), Ordered q a b ∧ G = spectralMat V (spec q a b) ∧
    (a^2+b^2)/32 ≤ S q - ∑ j, (beta G j)^2 ∧
    (S q - (∑ j, (beta G j)^2) = 0 ↔ a = 0 ∧ b = 0) ∧
    ∀ j i l, i ≠ l → signD j i = signD j l →
      |16*Complex.normSq (G i l) + 4*(1-q)*q - (beta G j)^2| ≤
        11*(1-2*q)*Real.sqrt (a^2+b^2) := by
  exact Birrell.Decode.lemma1 hg hn

def FrameWeights (A : M 4 4) (q : ℝ) (w : Fin 3 → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ j,
    (bias A j)^2 = 4*(1-q)*q + (1-2*q)^2*w j ∧
    ∀ i l, i ≠ l → signD j i = signD j l → overlap A i l = (1-2*q)^2*w j

theorem lemma2 {q : ℝ} {A : M 4 4} {V : unitary (M 4 4)}
    (lo : 0 ≤ q) (hi : q < 1/2) (ha : WeightedFour A)
    (he : Aᴴ*A = spectralMat V (spec q 0 0)) :
    ∃ w, FrameWeights A q w := by
  exact Birrell.Decode.lemma2 lo hi ha he

theorem lemma2_converse {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/2)
    (w : Fin 3 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    ∃ (A P : M 4 4) (V : unitary (M 4 4)), WeightedFour A ∧
      Aᴴ*A = spectralMat V (spec q 0 0) ∧ IsStarProjection P ∧ P.rank=2 ∧
      (∀ i, 1-(P * letters4 A i).trace.re=q) ∧ FrameWeights A q w := by
  exact Birrell.Decode.lemma2_converse lo hi w hw hs

theorem theorem1_family {e x y z : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hw : x^2+y^2+z^2=1) :
    ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (O : Fin 3 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank=2 ∧
      (∀ i, 1-(P*ρ i).trace.re=e) ∧ (∀ j, BinaryObservable (O j)) ∧
      (∑ j, (response (withPrior ρ) O j)^2) = S e ∧
      ∀ j, 0 ≤ response (withPrior ρ) O j ∧
        (response (withPrior ρ) O j)^2 = 4*(1-e)*e + (1-2*e)^2 * (![x,y,z] j)^2 := by
  exact Birrell.Decode.theorem1_family lo hi hw

end LeakageSpec.Decode

namespace LeakageSpec.Decode.Classify

/- Equality. The same three signed biases must work outside one null set. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def PhysicalSpectrum (e : ℝ) (P H : Mat) : Prop :=
  ∃ Q : Mat, IsStarProjection Q ∧ P*Q=0 ∧
    Q.rank ≤ 2 ∧ (0 < e → Q.rank = 2) ∧
    H = (((1-e)/2:ℝ):ℂ) • P + ((e/2:ℝ):ℂ) • Q

def Best (ρ : Fin 4 → Mat) (O : Fin 3 → Mat) :=
  ∀ j, |response (withPrior ρ) O j| = traceNorm (walsh (withPrior ρ) j)

def Conditions (e : ℝ) (b : Fin 3 → ℝ) (ρ : Fin 4 → Mat) (P : Mat) (O : Fin 3 → Mat) :=
  (∀ i, (ρ i).rank = 1) ∧ PhysicalSpectrum e P (meanState ρ) ∧
    Best ρ O ∧ response (withPrior ρ) O = b

def Perfect (b : Fin 3 → ℝ) (ρ : Fin 4 → Mat) (O : Fin 3 → Mat) :=
  ∀ j i, O j * ρ i = ((b j*signD j i:ℝ):ℂ) • ρ i

open scoped Classical in
def pureLettersSet (ρ : Fin 4 → Mat) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => ρ i * ρ i = ρ i)

def conditional (ρ : Fin 4 → Mat) (O : Fin 3 → Mat) (j : Fin 3) (i : Fin 4) : ℝ :=
  signD j i * (O j * ρ i).trace.re

theorem zero_readout (W : Matrix ι (Fin 4) ℂ) (j : Fin 3)
    (z : traceNorm (walsh (pureLetters W) j) = 0) :
    walsh (pureLetters W) j = 0 ∧
    ∀ O : Matrix ι ι ℂ, (O * walsh (pureLetters W) j).trace.re = 0 := by
  exact Birrell.Decode.Classify.zero_readout W j z

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {e : ℝ} {ρ : ∀ w, Fin 4 → M (d w) (d w)}
    {P : ∀ w, M (d w) (d w)} {O : ∀ w, Fin 3 → M (d w) (d w)}

def Game (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w))
    (O : ∀ w, Fin 3 → M (d w) (d w)) : Prop :=
  (∀ᵐ w ∂μ, (∀ i, Density (ρ w i)) ∧ IsStarProjection (P w) ∧
      (P w).rank = 2 ∧ ∀ j, BinaryObservable (O w j)) ∧
  (∀ j, Integrable (fun w => response (withPrior (ρ w)) (O w) j) μ) ∧
    Integrable (fun w => paperCost (P w) (ρ w)) μ

def Caps (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w)) (e : ℝ) : Prop :=
  ∀ᵐ w ∂μ, ∀ i, 1-(P w*ρ w i).trace.re ≤ e

def Allowed (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w)) (e : ℝ) : Prop :=
  (∫ w, paperCost (P w) (ρ w) ∂μ) ≤ e ∨ Caps μ ρ P e

def vector (μ : Measure Ω) (ρ : ∀ w, Fin 4 → M (d w) (d w)) (O : ∀ w, Fin 3 → M (d w) (d w)) :=
  avg μ (fun w => response (withPrior (ρ w)) (O w))

theorem theorem1_squared (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e) :
    (∑ j, (vector μ ρ O j)^2) = S e ↔
      ∃ b, ∀ᵐ w ∂μ, Conditions e b (ρ w) (P w) (O w) := by
  exact Birrell.Decode.Classify.theorem1_squared lo lt g bd

theorem theorem1_mean (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e) :
    (∑ j, vector μ ρ O j)/3 = C e ↔
      ∀ᵐ w ∂μ, Conditions e (fun _ => C e) (ρ w) (P w) (O w) := by
  exact Birrell.Decode.Classify.theorem1_mean lo lt g bd

theorem theorem1_population (lo : 0 ≤ e) (lt : e < 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e)
    (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    ∀ᵐ w ∂μ, (∀ i, 1-(P w*ρ w i).trace.re = e) ∧
      ∀ Q : M (d w) (d w), IsStarProjection Q → Q.rank ≤ 2 →
        e ≤ paperCost Q (ρ w) ∧ (paperCost Q (ρ w)=e ↔ Q=P w) := by
  exact Birrell.Decode.Classify.theorem1_population lo lt g bd he

theorem theorem1_responses (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (g : Game μ ρ P O) (bd : Allowed μ ρ P e) :
    (∑ j, vector μ ρ O j)/3 = C e ↔
      ∀ᵐ w ∂μ, ∀ j i, conditional (ρ w) (O w) j i = C e := by
  exact Birrell.Decode.Classify.theorem1_responses lo hi g bd

theorem squared_responses (lo : 0 ≤ e) (lt : e < 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    ∀ᵐ w ∂μ, ∀ j, vector μ ρ O j ≠ 0 → ∀ i,
      conditional (ρ w) (O w) j i = vector μ ρ O j := by
  exact Birrell.Decode.Classify.squared_responses lo lt g bd he

theorem positive_budget_responses (lo : 0 < e) (lt : e < 1/2) (g : Game μ ρ P O)
    (bd : Allowed μ ρ P e) (he : ∑ j, (vector μ ρ O j)^2 = S e) :
    ∀ᵐ w ∂μ, ∀ j i, conditional (ρ w) (O w) j i = vector μ ρ O j := by
  exact Birrell.Decode.Classify.positive_budget_responses lo lt g bd he

theorem endpoint_squared (g : Game μ ρ P O) (bd : Allowed μ ρ P (1/2)) :
    (∑ j, (vector μ ρ O j)^2) = S (1/2) ↔
    ∃ b : Fin 3 → ℝ, (∀ j, |b j|=1) ∧ ∀ᵐ w ∂μ, Perfect b (ρ w) (O w) := by
  exact Birrell.Decode.Classify.endpoint_squared g bd

theorem endpoint_maximal (g : Game μ ρ P O) (bd : Allowed μ ρ P (1/2)) :
    (∑ j, vector μ ρ O j)/3 = C (1/2) ↔
    ∀ᵐ w ∂μ, Perfect (fun _ => 1) (ρ w) (O w) := by
  exact Birrell.Decode.Classify.endpoint_maximal g bd

theorem endpoint_plane (g : Game μ ρ P O) (bd : Allowed μ ρ P (1/2))
    (eq : ∑ j, (vector μ ρ O j)^2 = S (1/2)) :
    ∀ᵐ w ∂μ, (∀ i j, i ≠ j → ρ w i * ρ w j = 0) ∧ paperCost (P w) (ρ w) = 1/2 ∧
      (∑ i ∈ pureLettersSet (ρ w), ρ w i)*P w = P w ∧
      2 ≤ (pureLettersSet (ρ w)).card := by
  exact Birrell.Decode.Classify.endpoint_plane g bd eq

theorem endpoint_caps (g : Game μ ρ P O) (bd : Caps μ ρ P (1/2))
    (eq : ∑ j, (vector μ ρ O j)^2 = S (1/2)) :
    ∀ᵐ w ∂μ, (∀ i j, i ≠ j → ρ w i * ρ w j = 0) ∧
      ∀ i, (ρ w i).rank=1 ∧ (P w * ρ w i).trace.re=1/2 := by
  exact Birrell.Decode.Classify.endpoint_caps g bd eq

local notation "Col" => Matrix ι (Fin 3) ℂ
local notation "Sq" => M 3 3

def ThreePOVM (D : Fin 3 → Mat) := (∀ i, (D i).PosSemidef) ∧ ∑ i, D i = 1

def exclusionSum (X : Col) (D : Fin 3 → Mat) := ∑ i, ((Xᴴ * D i * X) i i).re

theorem lemma3 (X : Col)
    (hd : ∀ i, (Xᴴ*X) i i = 1)
    (rot : ∀ i j : Fin 3, (Xᴴ*X) (i+1) (j+1) = (Xᴴ*X) i j) :
    ∃ (s : Fin 3 → ℝ) (V : unitary Sq), Antitone s ∧ (∀ i, 0 ≤ s i) ∧
      Xᴴ*X = spectralMat V s ∧
      IsLeast {l : ℝ | ∃ D : Fin 3 → Mat, ThreePOVM D ∧ exclusionSum X D = l}
        ((max (Real.sqrt (s 0)-Real.sqrt (s 1)-Real.sqrt (s 2)) 0)^2/3) := by
  exact Birrell.Decode.Classify.lemma3 X hd rot

end LeakageSpec.Decode.Classify

namespace LeakageSpec.Decode

/- The score is success probability minus the penalty times the SUM of errors. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def valid (k : Count) (D : Fin 4 → Mat) :=
  (∀ i, (D i).PosSemidef) ∧ ∑ i,D i = 1 ∧ (k = .three → ∃ i, D i = 0)

def success (O : Fin 3 → Mat) (ρ : Fin 4 → Mat) :=
  1/2 + (∑ j, response (withPrior ρ) O j)/6

def trial (ν : Budget) (k : Count) (e c p l : ℝ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ valid k D ∧
    (ν = .cap → ∀ i, 1-(P*ρ i).trace.re ≤ e) ∧
    c = paperCost P ρ ∧ p = success O ρ ∧ l = matchLoss ρ D

def strategy (ν : Budget) (k : Count) (e p l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c u v : Ω → ℝ), Integrable c μ ∧ Integrable u μ ∧ Integrable v μ ∧
    (∀ᵐ w ∂μ, trial ν k e (c w) (u w) (v w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ p = (∫ w,u w ∂μ) ∧ l = ∫ w,v w ∂μ

def attainable (ν : Budget) (k : Count) (e γ : ℝ) : Set ℝ :=
  {z | ∃ p l, strategy ν k e p l ∧ z = p-γ*l}

def optimum (ν : Budget) (k : Count) (e γ : ℝ) := sSup (attainable ν k e γ)

def optimizedGap (ν : Budget) (e γ : ℝ) := R e - optimum ν .three e γ

def pureScore (A : Matrix ι (Fin 4) ℂ) (O : Fin 3 → Mat) :=
  1/2 + (∑ j, response (pureLetters A) O j)/6

def critical : ℝ := (2 - Real.sqrt 3)/4

def L3 (e : ℝ) : ℝ :=
  (max (Real.sqrt (2*(1-e)) - 1 - Real.sqrt (2*e)) 0)^2/3

def alpha : Budget → ℝ
  | .mean => 21*Real.sqrt 2/76
  | .cap => 5*Real.sqrt 2/18

def gapCoeff (v : Budget) (γ : ℝ) := 4*γ*alpha v/(alpha v + 3*γ)

end LeakageSpec.Decode

namespace LeakageSpec.Decode.Att

variable {e : ℝ}

theorem attainment (ν : Budget) (k : Count) (lo : 0 ≤ e) (γ : ℝ) :
    IsGreatest (attainable ν k e γ) (optimum ν k e γ) := by
  exact Birrell.Decode.Att.attainment ν k lo γ

end LeakageSpec.Decode.Att

namespace LeakageSpec.Decode

/- Stability. Columns have norm 1/2. The four draws are independent given the seed. -/

structure SpectralDraw {d : ℕ} (ρ : Fin 4 → M d d) (n : ℕ) where
  w : Fin 4 → Fin n → ℝ
  X : Fin 4 → M d n
  nn : ∀ i j, 0 ≤ w i j
  total : ∀ i, ∑ j, w i j = 1
  orth : ∀ i, (X i)ᴴ * X i = (1/4:ℂ) • (1 : M n n)
  decomp : ∀ i, withPrior ρ i = X i * Matrix.diagonal (fun j => (w i j:ℂ)) * (X i)ᴴ

namespace SpectralDraw
variable {d n : ℕ} {ρ : Fin 4 → M d d} (s : SpectralDraw ρ n)

def weight (x : Fin 4 → Fin n) := ∏ i, s.w i (x i)

def tuple (x : Fin 4 → Fin n) : M d 4 := Matrix.of fun a i => s.X i a (x i)

end SpectralDraw

def targetH (e : ℝ) := (1-2*e)/Real.sqrt 3

def pairs4 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2

theorem pairs4_nonempty : pairs4.Nonempty := ⟨(0,1),by decide⟩

def stabilityError (k : ℕ) (e : ℝ) (G : M 4 4) (a b : ℝ) :=
  a^2+b^2 + pairs4.sup' pairs4_nonempty (fun p =>
    (Real.sqrt (16*Complex.normSq (G p.1 p.2))^k - targetH e^k)^2)

def tupleError {d : ℕ} (k : ℕ) (e : ℝ) (A : M d 4) (r : ℝ) : Prop :=
  ∃ (q a b : ℝ) (V : unitary (M 4 4)), Ordered q a b ∧
    Aᴴ*A = spectralMat V (spec q a b) ∧ r=stabilityError k e (Aᴴ*A) a b

def meanBias (v : Fin 3 → ℝ) := (∑ j, v j)/3

def stabilityDeficit (e : ℝ) (v : Fin 3 → ℝ) := 6*C e*(C e-meanBias v)

def refinedSeed (ν : Budget) (k : ℕ) (e c : ℝ) (v : Fin 3 → ℝ) (N : ℝ) : Prop :=
  ∃ (d n : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d)
    (s : SpectralDraw ρ n) (r : (Fin 4 → Fin n) → ℝ),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ (ν = .cap → ∀ i, 1-(P*ρ i).trace.re ≤ e) ∧
    (∀ x, tupleError k e (s.tuple x) (r x)) ∧
    c = paperCost P ρ ∧ v = response (withPrior ρ) O ∧ N = ∑ x, s.weight x * r x

def refinedLaw (ν : Budget) (k : ℕ) (e : ℝ) (v : Fin 3 → ℝ) (N : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c : Ω → ℝ) (b : Ω → Fin 3 → ℝ) (u : Ω → ℝ),
    Integrable c μ ∧ (∀ j, Integrable (fun w => b w j) μ) ∧ AEStronglyMeasurable u μ ∧
    (∀ᵐ w ∂μ, refinedSeed ν k e (c w) (b w) (u w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ v = avg μ b ∧ N = ∫ w,u w ∂μ

def admissibleStability (ν : Budget) (E K : ℝ) : Prop :=
  ∀ e : ℝ, 0 ≤ e → e ≤ E → ∀ (b : Fin 3 → ℝ) (u : ℝ),
    refinedLaw ν 1 e b u → u ≤ K * stabilityDeficit e b

def optimalStability (ν : Budget) (E : ℝ) :=
  sInf {K : ℝ | admissibleStability ν E K}

/- Changing the record name preserves every spectral draw, including all
zero-weight and degenerate choices. This equality is used in both directions
because the least stability constant quantifies over all laws. -/
theorem sameSeed : refinedSeed = Birrell.Decode.refinedSeed := by
  funext ν k e c v N
  apply propext
  constructor
  · rintro ⟨d,n,ρ,P,O,s,r,h⟩
    exact ⟨d,n,ρ,P,O,⟨s.w,s.X,s.nn,s.total,s.orth,s.decomp⟩,r,h⟩
  · rintro ⟨d,n,ρ,P,O,s,r,h⟩
    exact ⟨d,n,ρ,P,O,⟨s.w,s.X,s.nn,s.total,s.orth,s.decomp⟩,r,h⟩

theorem sameLaw : refinedLaw = Birrell.Decode.refinedLaw := by
  funext ν k e v N
  unfold refinedLaw
  rw [sameSeed]
  rfl

theorem sameAdmissible : admissibleStability = Birrell.Decode.admissibleStability := by
  funext ν E K
  unfold admissibleStability
  rw [sameLaw]
  rfl

theorem theorem2 (ν : Budget) :
    (∀ E : ℝ, 0 ≤ E → E < 1/2 →
      admissibleStability ν E ((Real.sqrt 8 / (1-2*E)+128)^2) ∧
      IsLeast {K : ℝ | admissibleStability ν E K} (optimalStability ν E)) ∧
    Tendsto (fun E : ℝ => (1-2*E)^2 * optimalStability ν E)
      (𝓝[<] (1/2 : ℝ)) (𝓝 8) := by
  unfold optimalStability
  rw [sameAdmissible]
  exact Birrell.Decode.theorem2 ν

section
variable {ν : Budget} {e N : ℝ} {v : Fin 3 → ℝ}

theorem stability_squared (lo : 0 ≤ e) (hi : e ≤ 1/2) (h : refinedLaw ν 2 e v N) :
    N ≤ 4128*stabilityDeficit e v := by
  rw [sameLaw] at h
  exact Birrell.Decode.stability_squared lo hi h

end

/- Optimised gap. Choice labels the omitted state by 3, i.e. the fourth input. -/

def J : M 4 4 := Matrix.diagonal ![1,1,0,0]

abbrev Data := M 4 4 × (Fin 3 → M 4 4) × (Fin 4 → M 4 4)

def feasible : Set Data :=
  {z | WeightedFour z.1 ∧ (∀ j, BinaryObservable (z.2.1 j)) ∧ NullExclusion z.2.2}

def fullGram (A : M 4 4) : M 4 4 := (4:ℂ) • (Aᴴ * A)

def loss (z : Data) := matchLoss (letters4 z.1) z.2.2

def cycle : Fin 4 → Fin 4 := ![1,2,0,3]

def cyclic (H : M 4 4) : Prop := ∀ i j, H (cycle i) (cycle j) = H i j

structure Choice (v : Budget) (e : ℝ) where
  z : Data
  ok : z ∈ feasible
  omitted : z.2.2 3 = 0
  symmetry : cyclic (fullGram z.1)
  cost : paperCost J (letters4 z.1) = e
  cap : v = .cap → ∀ i, 1 - (J*letters4 z.1 i).trace.re ≤ e

namespace Choice
variable {v : Budget} {e : ℝ}

def value (c : Choice v e) (γ : ℝ) := pureScore c.z.1 c.z.2.1 - γ*loss c.z

end Choice

def convertChoice {v : Budget} {e : ℝ} (c : Birrell.Decode.Choice v e) : Choice v e :=
  ⟨c.z,c.ok,c.omitted,c.symmetry,c.cost,c.cap⟩

theorem theorem3 :
    (∀ (v : Budget) (e : ℝ), 0 ≤ e → e ≤ 1/2 →
      (∀ γ : ℝ, 0 < γ → optimum v .four e γ = R e) ∧
      IsLeast {l | strategy v .three e (R e) l} (L3 e) ∧
      (∀ γ : ℝ, 0 < γ →
        (e < critical → 0 < optimizedGap v e γ ∧ optimizedGap v e γ < γ*L3 e) ∧
        (critical ≤ e → optimizedGap v e γ = 0)) ∧
      Tendsto (fun γ => optimizedGap v e γ/γ) (𝓝[>] 0) (𝓝 (L3 e))) ∧
    ∃ δ₀ M : ℝ, 0 < δ₀ ∧ 0 ≤ M ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      |optimizedGap v (critical-δ) γ - gapCoeff v γ * δ^2| ≤ M*γ*δ^3/(1+γ) ∧
      ∃ c : Choice v (critical-δ), IsGreatest (attainable v .three (critical-δ) γ) (c.value γ) := by
  obtain ⟨globalPart,r,M,hr,hm,localPart⟩ := Birrell.Decode.theorem3
  refine ⟨globalPart,r,M,hr,hm,?_⟩
  intro v δ γ hd hu hg
  obtain ⟨bound,c,optimal⟩ := localPart v δ γ hd hu hg
  exact ⟨bound,convertChoice c,optimal⟩

theorem theorem3_relative :
    ∃ δ₀ B : ℝ, 0 < δ₀ ∧ 0 ≤ B ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      |optimizedGap v (critical-δ) γ/(gapCoeff v γ*δ^2)-1| ≤ B*δ := by
  exact Birrell.Decode.theorem3_relative

theorem separate_caps_strict {γ : ℝ} (hg : 0 < γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      optimum .cap .three (critical-δ) γ < optimum .mean .three (critical-δ) γ := by
  exact Birrell.Decode.separate_caps_strict hg

/- Additional global estimate from the separate supporting note. -/

theorem uniform_order_351 (v : Budget) {e γ : ℝ}
    (lo : 0 ≤ e) (hi : e ≤ critical) (hg : 0 < γ) :
    γ/(1+γ)*(critical-e)^2/120000 ≤ optimizedGap v e γ ∧
    optimizedGap v e γ ≤ 351*(γ/(1+γ))*(critical-e)^2 := by
  exact Birrell.Decode.uniform_order_351 v lo hi hg

local notation "Sq" => M 4 4

def gauge (e : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ) (H : Sq) :=
  (Matrix.diagonal u)ᴴ * H.submatrix e e * Matrix.diagonal u

end LeakageSpec.Decode

namespace LeakageSpec.Decode.Cross.Cyc

/- Proposition 1. Here the columns have norm one. The cyclic restriction
includes the choice of omitted label, phases, and either orientation. -/
local notation "Four" => Fin 4
local notation "Sq" => M 4 4
variable {d : ℕ}

def entries (H : Sq) (x y r : ℝ) : Prop :=
  H 0 1 = x + y * Complex.I ∧ H 1 2 = x + y * Complex.I ∧
  H 2 0 = x + y * Complex.I ∧ H 0 3 = r ∧ H 1 3 = r ∧ H 2 3 = r

def oriented (H : Sq) : Prop :=
  ∃ x y r : ℝ, entries H x y r ∧ 0 ≤ y ∧ 0 ≤ r

def phases (u : Four → ℂ) : Prop := ∀ i, star (u i) * u i = 1

def identified (H : Sq) (m : Four) : Prop :=
  ∃ (σ : Equiv.Perm Four) (u : Four → ℂ), σ 3 = m ∧ phases u ∧
    (oriented (gauge σ u H) ∨ oriented ((gauge σ u H).map fun z => star z))

def normalized (X : M d 4) : Prop := ∀ i, (Xᴴ * X) i i = 1

def originalAt (P : M d d) (ν : Budget) (e q p l : ℝ) : Prop :=
  ∃ (X : M d 4) (O : Fin 3 → M d d) (D : Fin 4 → M d d) (m : Fin 4),
    normalized X ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ (∀ i, (D i).PosSemidef) ∧ ∑ i, D i = 1 ∧
    D m = 0 ∧ identified (Xᴴ * X) m ∧
    (ν = .cap → ∀ i, 1-(P * pureLetters X i).trace.re ≤ e) ∧
    q = paperCost P (pureLetters X) ∧ p = success O (pureLetters X) ∧
    l = matchLoss (pureLetters X) D

def component (ν : Budget) (e q p l : ℝ) : Prop :=
  ∃ d : ℕ, ∃ P : M d d, originalAt P ν e q p l

def shared (ν : Budget) (e p l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c u v : Ω → ℝ), Integrable c μ ∧ Integrable u μ ∧ Integrable v μ ∧
    (∀ᵐ w ∂μ, component ν e (c w) (u w) (v w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ p = (∫ w,u w ∂μ) ∧ l = ∫ w,v w ∂μ

def scoreSet (ν : Budget) (e γ : ℝ) : Set ℝ :=
  {s | ∃ p l, shared ν e p l ∧ s = p-γ*l}

def paperOptimum (ν : Budget) (e : ℝ) := sSup (scoreSet ν e (1/5))

def crossing (ν : Budget) :=
  sInf {e ∈ Set.Icc (0:ℝ) (1/2) | R 0 < paperOptimum ν e}

def unrestrictedCrossing (ν : Budget) :=
  sInf {e ∈ Set.Icc (0:ℝ) (1/2) | R 0 < optimum ν .three e (1/5)}

theorem proposition1 :
    (0.0027489 ≤ crossing .mean ∧ crossing .mean ≤ 0.0027490) ∧
    (0.0027809 ≤ crossing .cap ∧ crossing .cap ≤ 0.0027810) ∧
    unrestrictedCrossing .mean ≤ 0.0027490 ∧ unrestrictedCrossing .cap ≤ 0.0027810 := by
  exact Birrell.Decode.Cross.Cyc.proposition1

end LeakageSpec.Decode.Cross.Cyc

namespace LeakageSpec.Decode

/- Geometry. Divide by the projected norms to obtain squared overlap 1/3. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ}

def Shape (q : ℝ) (P : Mat) (A : Matrix ι (Fin 4) ℂ) : Prop :=
  (∀ i, (Aᴴ * P * A) i i = ((1-q:ℝ):ℂ)/4) ∧
  ∀ i l, i ≠ l →
    16 * Complex.normSq ((Aᴴ*A) i l) = (1-2*q)^2/3 ∧
    16 * Complex.normSq ((Aᴴ*P*A) i l) = (1-q)^2/3

theorem theorem1 {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ρ : ∀ w, Fin 4 → M (d w) (d w)) (P : ∀ w, M (d w) (d w)) (O : ∀ w, Fin 3 → M (d w) (d w))
    (h : ∀ᵐ w ∂μ, (∀ i, Density (ρ w i)) ∧ IsStarProjection (P w) ∧
      (P w).rank = 2 ∧ ∀ j, BinaryObservable (O w j))
    (iv : ∀ j, Integrable (fun w => response (withPrior (ρ w)) (O w) j) μ)
    (ic : Integrable (fun w => paperCost (P w) (ρ w)) μ)
    (budget : (∫ w, paperCost (P w) (ρ w) ∂μ) ≤ e ∨
      ∀ᵐ w ∂μ, ∀ i, 1-(P w*ρ w i).trace.re ≤ e) :
    let b := avg μ (fun w => response (withPrior (ρ w)) (O w))
    (∑ j, (b j)^2) ≤ S e ∧ (∑ j,b j)/3 ≤ C e ∧
    (e < 1/2 → (∑ j,b j)/3 = C e → ∀ᵐ w ∂μ,
      ∃ A, WeightedFour A ∧ (∀ i, withPrior (ρ w) i = pureLetters A i) ∧ Shape e (P w) A) := by
  exact Birrell.Decode.theorem1 (μ := μ) (d := d) lo hi ρ P O h iv ic budget

end LeakageSpec.Decode

namespace LeakageSpec.Decode.PerInput

/- Per-input caps AFTER averaging the seed give precisely the mean model. -/

abbrev Leakage := Fin 4 → ℝ

abbrev Bias := Fin 3 → ℝ

abbrev Outcome := Leakage × Bias × ℝ

def leaks {d : ℕ} (P : M d d) (ρ : Fin 4 → M d d) (i : Fin 4) :=
  1-(P*ρ i).trace.re

def cost (t : Leakage) : ℝ := (∑ i, t i)/4

def outputs {d : ℕ} (n : ℕ) (D : Fin 4 → M d d) :=
  (∀ i, (D i).PosSemidef) ∧ (∑ i,D i) = 1 ∧
  ∃ s : Finset (Fin 4), s.card ≤ n ∧ ∀ i ∉ s, D i = 0

def plays (n : ℕ) : Set Outcome :=
  {z | ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ outputs n D ∧
    z = (leaks P ρ,response (withPrior ρ) O,matchLoss ρ D)}

def inputBudget (n : ℕ) (e : ℝ) (v : Bias) (l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (a : Ω → Leakage) (b : Ω → Bias) (u : Ω → ℝ),
    (∀ i, Integrable (fun w => a w i) μ) ∧
    (∀ j, Integrable (fun w => b w j) μ) ∧ Integrable u μ ∧
    (∀ᵐ w ∂μ, (a w,b w,u w) ∈ plays n) ∧
    (∀ i, (∫ w, a w i ∂μ) ≤ e) ∧ v = avg μ b ∧ l = ∫ w,u w ∂μ

def meanBudget (n : ℕ) (e : ℝ) (v : Bias) (l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c : Ω → ℝ) (b : Ω → Bias) (u : Ω → ℝ), Integrable c μ ∧
    (∀ j, Integrable (fun w => b w j) μ) ∧ Integrable u μ ∧
    (∀ᵐ w ∂μ, ∃ t, (t,b w,u w) ∈ plays n ∧ cost t = c w) ∧
    (∫ w, c w ∂μ) ≤ e ∧ v = avg μ b ∧ l = ∫ w,u w ∂μ

variable {n : ℕ} {e l : ℝ} {v : Bias}

theorem equivalence : inputBudget n e v l ↔ meanBudget n e v l := by
  exact Birrell.Decode.PerInput.equivalence (n := n) (e := e) (v := v) (l := l)

end LeakageSpec.Decode.PerInput

namespace LeakageSpec.Decode

/- Local curvature and the analytic branch. The chart has nine real coordinates. -/

local notation "Mat" => M 4 4
local notation "Param" => ℝ × ℝ × ℝ

def scaled (s : Fin 4 → ℝ) : M 4 4 := Matrix.diagonal fun k => (Real.sqrt (s k) : ℂ)

def wt (τ : ℝ) (m i : Fin 4) := 1-τ+if i=m then 4*τ else 0

def tangentSlope (e : ℝ) := 8*(1-2*e)/(12*C e)

abbrev Chart := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

def centerH : Chart := (fun _ => 1/2,fun _ => 0,fun _ => 1/2)

def chart (p : Chart) : M 4 4 :=
  !![1, (p.2.1 0:ℂ) + p.2.2 0 * Complex.I, (p.2.1 2:ℂ) - p.2.2 2 * Complex.I, p.1 0;
     (p.2.1 0:ℂ) - p.2.2 0 * Complex.I, 1, (p.2.1 1:ℂ) + p.2.2 1 * Complex.I, p.1 1;
     (p.2.1 2:ℂ) + p.2.2 2 * Complex.I, (p.2.1 1:ℂ) - p.2.2 1 * Complex.I, 1, p.1 2;
     p.1 0, p.1 1, p.1 2, 1]

abbrev Triple := ℝ × ℝ × ℝ

def weightedH (τ : ℝ) (H : Mat) := scaled (wt τ 3) * H * scaled (wt τ 3)

def tailCost (H : Mat) := (4-traceNorm (H-1))/8

def priorGram (H : Mat) := (1/4:ℂ) • H

def rawScore (H : Mat) := 1/2 + (∑ j, beta (priorGram H) j)/6

def functional (s τ : ℝ) (H : Mat) := s*tailCost (weightedH τ H) - rawScore H

def onChart (p : ℝ × ℝ) (x : Chart) := functional p.1 p.2 (chart x)

def contactPair : ℝ × ℝ := (tangentSlope critical,0)

theorem local_curvature :
    ∃ μ ε : ℝ, 0<μ ∧ 0<ε ∧ ∀ᶠ p in 𝓝 contactPair,
      (∀ x ∈ Metric.ball centerH ε, ∀ v,
        μ*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (onChart p)) x v v) ∧
      ConvexOn ℝ (Metric.ball centerH ε) (onChart p) := by
  exact Birrell.Decode.local_curvature

def replicate3 (p : Triple) : Chart :=
  (fun _ => p.2.2, fun _ => p.1, fun _ => p.2.1)

def wtA (z : Param) : ℝ := (z.1+2)^2-9*z.2.2^2

def wtB (z : Param) : ℝ := -z.1*(z.1+2)+3*z.2.2^2

def wtC (z : Param) : ℝ := z.1^2+3*z.2.2^2

def wtK (z : Param) : ℝ := Real.sqrt 3*z.2.1

def wtDisc (z : Param) := wtA z*wtC z-(wtB z)^2

def wtGap (z : Param) := wtA z-(wtK z)^2

def wtS (z : Param) := Real.sqrt (wtDisc z / wtGap z)

def tauHat (z : Param) : ℝ := (wtK z * wtS z - wtB z) / wtA z

def wtRad (z : Param) (t : ℝ) : ℝ :=
  ((1-t)*z.1-2*t)^2+3*z.2.2^2*(1-t)*(1+3*t)

def wtCost (z : Param) (t : ℝ) : ℝ :=
  (2-(1-t)*wtK z-Real.sqrt (wtRad z t))/4

def contact : Param := (0,1/2,1/2)

def amplitude (x y : ℝ) :=
  Real.sqrt (1-x+Real.sqrt 3*y) - Real.sqrt (1+2*x) - Real.sqrt (1-x-Real.sqrt 3*y)

def cyclicLoss (x y : ℝ) := (max (amplitude x y) 0)^2/3

def shift : Budget → ℝ
  | .mean => 30/19
  | .cap => 14/9

def curvature : Budget → ℝ
  | .mean => 19*Real.sqrt 2/24
  | .cap => 9*Real.sqrt 2/8

def kappa := 2/Real.sqrt 3

def gram3 (p : Triple) := chart (replicate3 p)

def weightFor (v : Budget) (p : Triple) : ℝ :=
  match v with
  | .mean => 0
  | .cap => tauHat p

def costFor (v : Budget) (p : Triple) := wtCost p (weightFor v p)

def score3 (p : Triple) := rawScore (gram3 p)

def penalty3 (p : Triple) := cyclicLoss p.1 p.2.1

def rad3 (p : Triple) := Real.sqrt (wtC p)/Real.sqrt 3

def off3 (p : Triple) := (p.2.1-rad3 p)/2

def localCoords (v : Budget) (p : Triple) : Triple := (p.1, off3 p, critical-costFor v p)

def excess (p : Triple) : ℝ := deriv (wtCost p) 0

end LeakageSpec.Decode

namespace LeakageSpec.Decode.LemmaFive

abbrev L := Triple →L[ℝ] ℝ

def X : L := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

def Y : L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def Z : L := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def ex : Triple := (1,0,0)

def ey : Triple := (0,1,0)

def dir (a : Triple → ℝ) (u z : Triple) : ℝ := fderiv ℝ a z u

def piece (a : Triple → ℝ) (P Q : L) : Triple → ℝ := fun z => a z * (P z * Q z)

structure Model (v : Budget) where
  U : Triple → Triple
  au : AnalyticAt ℝ U 0
  at0 : U 0 = contact
  right : ∀ᶠ z in 𝓝 (0 : Triple), localCoords v (U z) = z
  left : ∀ᶠ p in 𝓝 contact, U (localCoords v p) = p
  A : Triple → ℝ
  B : Triple → ℝ
  H : Triple → ℝ
  a : AnalyticAt ℝ A 0
  b : AnalyticAt ℝ B 0
  h : AnalyticAt ℝ H 0
  a0 : A 0 = curvature v
  b0 : B 0 = curvature v * shift v ^ 2 + alpha v
  h0 : H 0 = 2 * curvature v * shift v
  form : ∀ᶠ z : Triple in 𝓝 0,
    piece A X X z + piece B Y Y z + piece H X Y z = R (critical-z.2.2)-score3 (U z)
  f : Triple → ℝ
  af : AnalyticAt ℝ f 0
  amp : ∀ z, f z = amplitude (U z).1 (U z).2.1
  f0 : f 0 = 0
  df : HasFDerivAt f ((3:ℝ) • (kappa • Z + Y)) 0

variable {v : Budget}

def Model.D (m : Model v) : Triple → ℝ :=
  fun z => piece m.A X X z + piece m.B Y Y z + piece m.H X Y z

section
variable (m : Model v)

abbrev Domain := (ℝ × ℝ) × Triple

abbrev I := Set.Icc (0:ℝ) 1

def point (q : Domain) : Triple := (q.2.1,q.2.2.1,q.1.1)

def grad (u : Triple) (q : Domain) : ℝ :=
  dir m.D u (point q) + 2/3 * q.1.2 * q.2.2.2 * dir m.f u (point q)

def constraint (q : Domain) : ℝ := m.f (point q) - (1-q.1.2)*q.2.2.2

def system (q : Domain) : Triple := (grad m ex q, grad m ey q, constraint m q)

end

def den (v : Budget) (t : ℝ) := alpha v*(1-t) + 3*t

def speedY (v : Budget) (t : ℝ) := -(3*t*kappa) / den v t

def speedW (v : Budget) (t : ℝ) := 3*kappa*alpha v / den v t

def speed (v : Budget) (t : ℝ) : Triple :=
  (-shift v*speedY v t,speedY v t,speedW v t)

structure Branch {v : Budget} (m : Model v) where
  g : ℝ × ℝ → Triple
  near : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), AnalyticAt ℝ g p ∧ system m (p,g p) = 0
  zero : ∀ t ∈ I, g (0,t) = 0

variable {m : Model v} (b : Branch m)

def Branch.z (p : ℝ × ℝ) : Triple := point (p,b.g p)

def Branch.physical (p : ℝ × ℝ) := m.U (b.z p)

def Branch.G (p : ℝ × ℝ) := m.D (b.z p) + p.2 * (1-p.2) * (b.g p).2.2 ^ 2 / 3

def Branch.Regular (p : ℝ × ℝ) : Prop :=
  AnalyticAt ℝ b.g p ∧ AnalyticAt ℝ b.physical p ∧ AnalyticAt ℝ b.G p ∧
  system m (p,b.g p) = 0 ∧ localCoords v (b.physical p) = b.z p ∧
  m.D (b.z p) = R (critical-p.1)-score3 (b.physical p)

def coeff (v : Budget) (t : ℝ) := 4*t*alpha v / den v t

def lam (γ : ℝ) := γ/(1+γ)

def Reached (v : Budget) (δ γ : ℝ) (p : Triple) : Prop :=
  ∃ c : Choice v (critical-δ),
    fullGram c.z.1 = gram3 p ∧ pureScore c.z.1 c.z.2.1 = score3 p ∧ loss c.z = penalty3 p ∧
    (v = .cap → ∀ i, 1-(J * letters4 c.z.1 i).trace.re = critical-δ) ∧
    IsGreatest (attainable v .three (critical-δ) γ) (c.value γ)

def Allocation (p : Triple) (δ γ : ℝ) : Prop :=
  ∃ c : Choice .mean (critical-δ),
    fullGram c.z.1 = gram3 p ∧ IsGreatest (attainable .mean .three (critical-δ) γ) (c.value γ) ∧
    paperCost J (letters4 c.z.1) = critical-δ ∧
    1-(J*letters4 c.z.1 3).trace.re - (critical-δ) = excess p ∧
    ∀ i : Fin 4, i ≠ 3 → 1-(J*letters4 c.z.1 i).trace.re = critical-δ-excess p/3

def Model.ChartAt (m : Model v) (z : Triple) : Prop :=
  AnalyticAt ℝ m.U z ∧ AnalyticAt ℝ m.D z ∧ AnalyticAt ℝ m.f z ∧
  (∀ᶠ y in 𝓝 z, localCoords v (m.U y) = y ∧
    m.D y = R (critical-y.2.2)-score3 (m.U y)) ∧
  (∀ᶠ p in 𝓝 (m.U z), m.U (localCoords v p) = p)

structure Slice (b : Branch m) (K M δ : ℝ) : Prop where
  neighbourhood : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((δ,t) : ℝ × ℝ), b.Regular p ∧ m.ChartAt (b.z p)
  taylor : ∀ t ∈ I, ‖b.g (δ,t) - δ • speed v t‖ ≤ K * δ^2
  free : b.g (δ,0) = (0,0,m.f (0,0,δ)) ∧ b.G (δ,0) = 0
  positive : 0 < δ → ∀ t ∈ I, 0 < (b.g (δ,t)).2.2 ∧
    (t < 1 → 0 < m.f (b.z (δ,t)))
  cubic : 0 < δ → ∀ t ∈ I, |b.G (δ,t)-coeff v t*δ^2| ≤ M*t*δ^3
  optimal : 0 < δ → ∀ γ : ℝ, 0 < γ → Reached v δ γ (b.physical (δ,lam γ)) ∧
    optimizedGap v (critical-δ) γ = b.G (δ,lam γ)
  omitted : v = .mean → 0 < δ → ∀ γ : ℝ, 0 < γ →
    let p := b.physical (δ,lam γ)
    Allocation p δ γ ∧ |excess p - 3*γ*δ/(19*(alpha .mean + 3*γ))| ≤ K * δ^2

theorem lemma5 :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ v : Budget, ∃ (m : Model v) (b : Branch m) (K : ℝ),
      0 < K ∧ (∀ t ∈ I, b.g (0,t) = 0 ∧ b.physical (0,t) = contact ∧
        fderiv ℝ b.g (0,t) (1,0) = speed v t) ∧
      ∀ δ : ℝ, |δ| ≤ r → Slice b K M δ := by
  obtain ⟨r,M,hr,hm,h⟩ := Birrell.Decode.LemmaFive.lemma5
  refine ⟨r,M,hr,hm,?_⟩
  intro v
  obtain ⟨a,c,K,hk,base,slices⟩ := h v
  let a' : Model v := ⟨a.U,a.au,a.at0,a.right,a.left,a.A,a.B,a.H,a.a,a.b,a.h,
    a.a0,a.b0,a.h0,a.form,a.f,a.af,a.amp,a.f0,a.df⟩
  let c' : Branch a' := ⟨c.g,c.near,c.zero⟩
  refine ⟨a',c',K,hk,base,?_⟩
  intro δ hd
  have s := slices δ hd
  refine ⟨?_,s.taylor,s.free,s.positive,s.cubic,?_,?_⟩
  · intro t ht
    exact s.neighbourhood t ht
  · intro pos γ hg
    obtain ⟨⟨w,hw⟩,eq⟩ := s.optimal pos γ hg
    exact ⟨⟨convertChoice w,hw⟩,eq⟩
  · intro model pos γ hg
    obtain ⟨⟨w,hw⟩,eq⟩ := s.omitted model pos γ hg
    exact ⟨⟨convertChoice w,hw⟩,eq⟩

end LeakageSpec.Decode.LemmaFive

end

