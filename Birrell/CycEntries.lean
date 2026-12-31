module

public import Birrell.CrossFamily

/-! The six entries in the manuscript, in full (unit-column) normalisation. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross.Cyc
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Four" => Fin 4
local notation "Sq" => M 4 4

/-- The three directed overlaps and the three links to the omitted letter.
All indices in the manuscript are shifted down by one here. -/
def entries (H : Sq) (x y r : ℝ) : Prop :=
  H 0 1 = x + y * Complex.I ∧ H 1 2 = x + y * Complex.I ∧
  H 2 0 = x + y * Complex.I ∧ H 0 3 = r ∧ H 1 3 = r ∧ H 2 3 = r

def oriented (H : Sq) : Prop :=
  ∃ x y r : ℝ, entries H x y r ∧ 0 ≤ y ∧ 0 ≤ r

def phases (u : Four → ℂ) : Prop := ∀ i, star (u i) * u i = 1

/-- Original labels and phases, with an arbitrary choice of the omitted label.
Either orientation is allowed via optional entrywise complex conjugation. -/
def identified (H : Sq) (m : Four) : Prop :=
  ∃ (σ : Equiv.Perm Four) (u : Four → ℂ), σ 3 = m ∧ phases u ∧
    (oriented (gauge σ u H) ∨ oriented ((gauge σ u H).map fun z => star z))

variable {H : Sq} {x y r : ℝ} {σ : Equiv.Perm Four} {u : Four → ℂ}

theorem entries_iff (hh : H.IsHermitian) (hd : ∀ i, H i i = 1) :
    entries H x y r ↔ H = gram3 (x,y,r) := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    have rev (i j) : H j i = star (H i j) := (hh.apply j i).symm
    have a' := (rev 0 1).trans (congrArg star a)
    have b' := (rev 1 2).trans (congrArg star b)
    have c' := (rev 2 0).trans (congrArg star c)
    have d' := (rev 0 3).trans (congrArg star d)
    have e' := (rev 1 3).trans (congrArg star e)
    have f' := (rev 2 3).trans (congrArg star f)
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [gram3,chart,replicate3,a,b,c,d,e,f,a',b',c',d',e',f',hd,sub_eq_add_neg]
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem oriented_iff (hh : H.IsHermitian) (hd : ∀ i, H i i = 1) :
    oriented H ↔ ∃ x y r : ℝ, H = gram3 (x,y,r) ∧ 0 ≤ y ∧ 0 ≤ r := by
  simp only [oriented,entries_iff hh hd]

theorem conjugated_iff (hh : H.IsHermitian) (hd : ∀ i, H i i = 1) :
    oriented (H.map fun z => star z) ↔
      ∃ x y r : ℝ, H = (gram3 (x,y,r)).map (fun z => star z) ∧ 0 ≤ y ∧ 0 ≤ r := by
  have hm : (H.map fun z => star z).IsHermitian := by
    change (H.map fun z => star z)ᴴ = _
    ext i j : 2
    simp only [conjTranspose_apply,Matrix.map_apply,star_star]
    exact (hh.apply j i).symm
  rw [oriented_iff hm (fun i => by simp [hd])]
  have inv (A : Sq) :
      ((A.map fun z => star z).map fun z => star z) = A := by ext; simp
  constructor
  · rintro ⟨a,b,c,h,hb,hc⟩
    exact ⟨a,b,c,by rw [← h,inv],hb,hc⟩
  · rintro ⟨a,b,c,h,hb,hc⟩
    exact ⟨a,b,c,by rw [h,inv],hb,hc⟩

theorem gauge_psd (hp : H.PosSemidef) (σ : Equiv.Perm Four) (u : Four → ℂ) :
    (gauge σ u H).PosSemidef :=
  (hp.submatrix σ).conjTranspose_mul_mul_same _

theorem gauge_diag (hd : ∀ i, H i i = 1) (σ : Equiv.Perm Four) (hu : phases u) (i) :
    gauge σ u H i i = 1 := by
  simpa [gauge,hd] using hu i

theorem gauge_order (σ τ : Equiv.Perm Four) (u : Four → ℂ) (H : Sq) :
    gauge (τ.trans σ) (u ∘ τ) H = (gauge σ u H).submatrix τ τ := by
  ext i j : 2
  simp [gauge]

theorem gauge_id (H : Sq) : gauge (Equiv.refl _) (fun _ => 1) H = H := by
  ext i j : 2
  simp [gauge]

end
end Birrell.Decode.Cross.Cyc
