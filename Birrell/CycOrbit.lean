module

public import Birrell.CycEntries
public import Birrell.CycModes

/-! Equivalence of the six-entry test and the Fourier coordinates. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross.Cyc
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Four" => Fin 4
local notation "Sq" => M 4 4

def modal (H : Sq) : Prop :=
  ∃ B V U : ℝ, H = gram3 (point B V U) ∧
    0 ≤ B ∧ 0 ≤ V ∧ V ≤ 3-B-V ∧ 0 ≤ U

variable {H : Sq} {m : Four} {u : Four → ℂ}

theorem oriented_modal (hp : H.PosSemidef) (hd : ∀ i, H i i = 1) :
    oriented H ↔ modal H :=
  (oriented_iff hp.isHermitian hd).trans (modes_iff hp)

/-- The optional conjugation is absorbed by reversing the order of two selected
labels. The same omitted label works, including when several effects are zero. -/
theorem identification_iff (hp : H.PosSemidef) (hd : ∀ i, H i i = 1) :
    identified H m ↔ ∃ (σ : Equiv.Perm Four) (u : Four → ℂ),
      σ 3 = m ∧ phases u ∧ modal (gauge σ u H) := by
  constructor
  · rintro ⟨σ,u,hem,hu,h|h⟩
    · exact ⟨σ,u,hem,hu,(oriented_modal (gauge_psd hp σ u) (gauge_diag hd σ hu)).mp h⟩
    · obtain ⟨x,y,r,hg,hy,hr⟩ := (conjugated_iff (gauge_psd hp σ u).isHermitian
        (gauge_diag hd σ hu)).mp h
      let τ := Equiv.swap (0:Four) 1
      refine ⟨τ.trans σ,u ∘ τ,?_,fun i => hu (τ i),?_⟩
      · simpa [τ,Equiv.swap_apply_def] using hem
      apply (modes_iff (gauge_psd hp _ _)).mp
      refine ⟨x,y,r,?_,hy,hr⟩
      rw [gauge_order,hg,reverse_gram]
      ext i j : 2
      simp [τ]
  · rintro ⟨σ,u,hem,hu,h⟩
    exact ⟨σ,u,hem,hu,Or.inl ((oriented_modal (gauge_psd hp σ u) (gauge_diag hd σ hu)).mpr h)⟩

theorem modal_identified (hp : H.PosSemidef) (hd : ∀ i, H i i = 1) (h : modal H) :
    identified H 3 :=
  (identification_iff hp hd).mpr ⟨Equiv.refl _,fun _ => 1,rfl,by intro; simp,
    by rw [gauge_id];exact h⟩

/-- The six-entry test is independent of how the original columns were phased
or ordered, provided the omitted label follows the permutation. -/
private theorem pull_identification (σ : Equiv.Perm Four) (hu : phases u)
    (h : identified (gauge σ u H) m) : identified H (σ m) := by
  obtain ⟨τ,v,hm,hv,hg⟩ := h
  let w := fun i => u (τ i) * v i
  have eq : gauge τ v (gauge σ u H) = gauge (τ.trans σ) w H := by
    ext i j : 2
    simp [gauge,w]
    ring
  rw [eq] at hg
  refine ⟨τ.trans σ,w,congrArg σ hm,fun i => ?_,hg⟩
  dsimp only [w]
  rw [star_mul]
  calc
    _ = star (v i) * (star (u (τ i)) * u (τ i)) * v i := by ring
    _ = 1 := by rw [hu (τ i),mul_one,hv i]

theorem identified_gauge (σ : Equiv.Perm Four) (hu : phases u) :
    identified (gauge σ u H) m ↔ identified H (σ m) := by
  refine ⟨pull_identification σ hu,fun h => ?_⟩
  let v := fun i => star (u (σ.symm i))
  have hv : phases v := by
    intro i
    dsimp only [v]
    rw [star_star,mul_comm];exact hu _
  have he : gauge σ.symm v (gauge σ u H) = H := by
    ext i j : 2
    have entry (p : Equiv.Perm Four) (s : Four → ℂ) (A : Sq) (a b : Four) :
        gauge p s A a b = star (s a) * A (p a) (p b) * s b := by simp [gauge]
    rw [entry,entry,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    dsimp only [v]
    rw [star_star]
    calc
      _ = star (u (σ.symm i)) * u (σ.symm i) * H i j *
          (star (u (σ.symm j)) * u (σ.symm j)) := by ring
      _ = _ := by rw [hu _,hu _,one_mul,mul_one]
  have a := pull_identification (H:=gauge σ u H) (m:=σ m) σ.symm hv (by rwa [he])
  rwa [Equiv.symm_apply_apply] at a

private theorem pull_conjugate (h : identified H m) :
    identified (H.map fun z => star z) m := by
  obtain ⟨σ,u,hm,hu,hg⟩ := h
  let v := fun i => star (u i)
  have he : gauge σ v (H.map fun z => star z) = (gauge σ u H).map fun z => star z := by
    ext i j : 2
    simp [v,gauge]
  refine ⟨σ,v,hm,fun i => ?_,?_⟩
  · dsimp only [v]
    rw [star_star,mul_comm];exact hu _
  · rw [he]
    rcases hg with a|a
    · right
      rwa [show ((gauge σ u H).map fun z => star z).map (fun z => star z) = gauge σ u H by ext; simp]
    · exact Or.inl a

theorem identified_conjugate :
    identified (H.map fun z => star z) m ↔ identified H m := by
  refine ⟨fun h => ?_,pull_conjugate⟩
  have a := pull_conjugate h
  rwa [show (H.map fun z => star z).map (fun z => star z) = H by ext; simp] at a

end
end Birrell.Decode.Cross.Cyc
