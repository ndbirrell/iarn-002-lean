module

public import Birrell.CurvChart

/-! A continuous phase convention, followed when necessary by swapping
the first two labels to select the same orientation at both contacts. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace GaugeFix
local notation "Sq" => M 4 4
local notation "Perm" => Equiv.Perm (Fin 4)

def phase (z : ℂ) : ℂ := z / ↑‖z‖

theorem phase_eq {z : ℂ} (hz : z ≠ 0) : star (phase z)*z = ↑‖z‖ := by
  have n : (↑‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [phase,Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
    mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,div_eq_iff n,sq]

theorem phase_unit {z : ℂ} (hz : z ≠ 0) : star (phase z)*phase z=1 := by
  have n : (↑‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  conv_lhs => rhs; unfold phase
  rw [← mul_div_assoc,phase_eq hz,div_self n]

def phases (H : Sq) (p : Perm) (i : Fin 4) := phase (H (p i) (p 3))

def fix (H : Sq) (p : Perm) := gauge p (phases H p) H

theorem entry (H : Sq) (p : Perm) (i j : Fin 4) :
    fix H p i j = star (phases H p i) * H (p i) (p j) * phases H p j := by
  simp [fix,gauge]

variable {H : M 4 4} {p : Equiv.Perm (Fin 4)}

theorem hd (hn : ∀ i,H i i=1) (hu : ∀ i,star (phases H p i)*phases H p i=1) :
    ∀ i,fix H p i i=1 := by
  intro i
  rw [entry,hn,mul_one,hu]

theorem he (hh : H.IsHermitian) (p : Perm) : (fix H p).IsHermitian := by
  apply Matrix.isHermitian_conjTranspose_mul_mul
  exact hh.submatrix _

theorem last (hn : ∀ i,H i i=1) (nz : ∀ i,H (p i) (p 3) ≠ 0) (i : Fin 4) :
    fix H p i 3 = ↑‖H (p i) (p 3)‖ := by
  have a : phases H p 3 = 1 := by simp [phases,phase,hn]
  rw [entry,a,mul_one]
  exact phase_eq (nz i)

theorem square {u : Fin 4 → ℂ} (hu : ∀ i,star (u i)*u i=1)
    (hs : (H-1)^2=(3/4:ℂ) • (1:Sq)) (p : Perm) :
    (gauge p u H-1)^2=(3/4:ℂ) • (1:Sq) := by
  let D := Matrix.diagonal u
  have d : Dᴴ*D=1 := by
    simp [D,diagonal_mul_diagonal]
    funext i
    exact hu i
  have e : D*Dᴴ=1 := by rw [mul_eq_one_comm]; exact d
  have a : (1:Sq).submatrix p p = 1 := by
    ext i j : 2
    simp [Matrix.one_apply]
  have b : gauge p u H-1 = Dᴴ*((H-1).submatrix p p)*D := by
    change _ = Dᴴ*(H.submatrix p p - (1:Sq).submatrix p p)*D
    rw [a,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,d];rfl
  have c : ((H-1).submatrix p p)*((H-1).submatrix p p) = (3/4:ℂ) • (1:Sq) := by
    rw [submatrix_mul_equiv,← pow_two,hs]
    change (3/4:ℂ) • (1:Sq).submatrix p p = _
    rw [a]
  rw [b,pow_two,Matrix.mul_assoc,← Matrix.mul_assoc D,← Matrix.mul_assoc D,e,
    Matrix.one_mul,Matrix.mul_assoc Dᴴ,← Matrix.mul_assoc _ _ D,c,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,d]

theorem unique (hh : H.IsHermitian) (hn : ∀ i,H i i=1)
    (hs : (H-1)^2=(3/4:ℂ) • (1:Sq))
    (ho : ∀ i l, i ≠ l → Complex.normSq (H i l)=1/4)
    (nz : ∀ i,H (p i) (p 3) ≠ 0) :
    fix H p = contactGram ∨ fix H p = contactGram.map star := by
  have hu (i) : star (phases H p i)*phases H p i=1 := phase_unit (nz i)
  refine contact_classify (he hh p) (hd hn hu) (square hu hs p) ?_ ?_
  · intro i l h
    have n (j) : Complex.normSq (phases H p j) = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_one,← Complex.mul_conj,mul_comm];exact hu j
    rw [entry,map_mul,map_mul,Complex.star_def,Complex.normSq_conj,n,n,one_mul,mul_one]
    exact ho _ _ (p.injective.ne h)
  · intro i _
    rw [last hn nz]
    exact Complex.zero_lt_real.mpr (norm_pos_iff.mpr (nz i))

theorem orient (p : Perm) (c : fix H p = contactGram.map star) :
    ∃ q : Perm, q 3=p 3 ∧ fix H q=contactGram := by
  let f : Perm := Equiv.swap 0 1
  have t : f 3=3 := by decide
  refine ⟨f.trans p,by simp [t],?_⟩
  have r : fix H (f.trans p)=(fix H p).submatrix f f := by
    ext i j : 2
    simp only [entry,submatrix_apply,Equiv.trans_apply,phases,t]
  rw [r,c]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [contactGram,Matrix.one_apply,
    show f 0=1 by decide,show f 1=0 by decide,show f 2=2 by decide,t,map_ofNat,one_div]


def read (G : Sq) : Chart :=
  (![ (G 0 3).re, (G 1 3).re, (G 2 3).re ],
   ![ (G 0 1).re, (G 1 2).re, (G 2 0).re ],
   ![ (G 0 1).im, (G 1 2).im, (G 2 0).im ])

theorem read_center : read contactGram = centerH := by
  rw [← chart_center]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;>
    norm_num [chart,centerH,read]

theorem inverse (hh : H.IsHermitian) (hn : ∀ i,H i i=1)
    (nz : ∀ i,H (p i) (p 3) ≠ 0) :
    chart (read (fix H p))=fix H p := by
  let G := fix H p
  have herm : G.IsHermitian := he hh p
  have d : ∀ i,G i i=1 := hd hn (fun i => phase_unit (nz i))
  have r (i : Fin 4) : ((G i 3).re : ℂ)=G i 3 := by
    unfold G
    rw [last hn nz,Complex.ofReal_re]
  have w (i : Fin 4) : G 3 i = G i 3 := by
    rw [← herm.apply 3 i,← r]
    simp
  have c (i j) : ((G i j).re : ℂ) - (G i j).im*Complex.I=G j i := by
    rw [← herm.apply j i]
    apply Complex.ext <;> simp
  change chart (read G)=G
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [chart,read,Complex.re_add_im,c,d,r,w]

theorem cont {z : Data} (nz : ∀ i,fullGram z.1 (p i) (p 3) ≠ 0) :
    ContinuousAt (fun a : Data => read (fix (fullGram a.1) p)) z := by
  have u (i) : ContinuousAt (fun a : Data => phases (fullGram a.1) p i) z := by
    unfold phases phase
    exact ContinuousAt.div (by unfold fullGram;fun_prop) (by unfold fullGram;fun_prop)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz i)))
  have h (i j) : ContinuousAt (fun a : Data => fix (fullGram a.1) p i j) z := by
    simp only [entry]
    have q : ContinuousAt (fun a : Data => fullGram a.1 (p i) (p j)) z := by
      unfold fullGram;fun_prop
    fun_prop
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_) <;>
    apply continuousAt_pi.mpr <;> intro i <;> fin_cases i <;> simp <;> fun_prop


theorem near (ε : ℝ) (hε : 0<ε) {z : Data} (hz : z ∈ feasible)
    (hd : defect critical z=0) (m : Fin 4) :
    ∀ᶠ a : Data in 𝓝 z, a ∈ feasible →
      ∃ (p : Perm) (u : Fin 4 → ℂ), p 3=m ∧ (∀ i,star (u i)*u i=1) ∧
        ∃ x ∈ Metric.ball centerH ε, chart x = gauge p u (fullGram a.1) := by
  have diag {a : Data} (ha : a ∈ feasible) (i) : fullGram a.1 i i=1 := by
    rw [fullGram,Matrix.smul_apply,diag_weighted.mp ha.1,smul_eq_mul]
    norm_num
  have herm (a : Data) : (fullGram a.1).IsHermitian := by
    change (fullGram a.1)ᴴ=fullGram a.1
    simp [fullGram]
  obtain ⟨hs,ho⟩ := contact_identities hz hd
  have all (i j) : fullGram z.1 i j ≠ 0 := by
    by_cases h : i=j
    · subst j
      rw [diag hz];exact one_ne_zero
    intro e
    have t := ho i j h
    rw [e] at t
    norm_num at t
  have ex : ∃ p : Perm, p 3=m ∧ fix (fullGram z.1) p=contactGram := by
    let p : Perm := Equiv.swap 3 m
    have hm : p 3=m := Equiv.swap_apply_left _ _
    rcases unique (p:=p) (herm z) (diag hz) hs ho (fun i => all _ _) with h|h
    · exact ⟨p,hm,h⟩
    · obtain ⟨q,r,t⟩ := orient p h
      exact ⟨q,r.trans hm,t⟩
  obtain ⟨p,hm,t⟩ := ex
  have e : ∀ᶠ a : Data in 𝓝 z, ∀ i, fullGram a.1 (p i) (p 3) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact (show ContinuousAt (fun a : Data => fullGram a.1 (p i) (p 3)) z by
      unfold fullGram;fun_prop).eventually_ne (all _ _)
  have g : ∀ᶠ a : Data in 𝓝 z, read (fix (fullGram a.1) p) ∈ Metric.ball centerH ε := by
    apply (cont (p:=p) (z:=z) (fun i => all _ _)).eventually
    simp only [t,read_center]
    exact Metric.ball_mem_nhds _ hε
  filter_upwards [e,g] with a ha ga
  intro b
  exact ⟨p,phases (fullGram a.1) p,hm,fun i => phase_unit (ha i),_,ga,
    inverse (herm a) (diag b) ha⟩

end GaugeFix

theorem gauge_near (ε : ℝ) (hε : 0<ε) :
    ∃ N : Set Data, IsOpen N ∧ (∀ z ∈ feasible, defect critical z=0 → z ∈ N) ∧
      ∀ z ∈ feasible, z ∈ N → ∀ m : Fin 4, ∃ (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ),
        p 3=m ∧ (∀ i,star (u i)*u i=1) ∧
        ∃ x ∈ Metric.ball centerH ε, chart x = gauge p u (fullGram z.1) := by
  let S : Set Data := {z | ∀ m : Fin 4, z ∈ feasible →
      ∃ (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ),
        p 3=m ∧ (∀ i,star (u i)*u i=1) ∧
        ∃ x ∈ Metric.ball centerH ε, chart x = gauge p u (fullGram z.1)}
  refine ⟨interior S,isOpen_interior,fun z hz hd => ?_,fun z hz h m => ?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (eventually_all.mpr (GaugeFix.near ε hε hz hd))
  · exact (show z ∈ S from interior_subset h) m hz

end
end Birrell.Decode
