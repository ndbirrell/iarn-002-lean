module

public import Birrell.CrossCheck
public import Birrell.CrossCovered

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


/-- Lookup does not require any assumption about how a tree was found.
Both children must check, including their common boundary. -/
theorem lookup {cap : Bool} {t : Tree} {j : Box} {b v h : ℝ}
    (hc : t.check cap j = true)
    (hb : b ∈ Set.Icc (j.b:ℝ) j.B) (hv : v ∈ Set.Icc (j.v:ℝ) j.V)
    (hh : h ∈ Set.Icc (j.h:ℝ) j.H) :
    ∃ (p : Dual) (k : Box), p.valid = true ∧ p.line.box cap k = true ∧
      b ∈ Set.Icc (k.b:ℝ) k.B ∧ v ∈ Set.Icc (k.v:ℝ) k.V ∧ h ∈ Set.Icc (k.h:ℝ) k.H := by
  induction t generalizing j with
  | tip p =>
    rw [Tree.check,Bool.and_eq_true] at hc
    exact ⟨p,j,hc.1,hc.2,hb,hv,hh⟩
  | cutB l r il ir =>
    simp only [Tree.check,Bool.and_eq_true] at hc
    obtain ⟨hl,hr⟩ := hc
    rcases le_total b (↑((j.b+j.B)/2):ℝ) with w|w
    · exact il hl ⟨hb.1,w⟩ hv hh
    · exact ir hr ⟨w,hb.2⟩ hv hh
  | cutV l r il ir =>
    simp only [Tree.check,Bool.and_eq_true] at hc
    obtain ⟨hl,hr⟩ := hc
    rcases le_total v (↑((j.v+j.V)/2):ℝ) with w|w
    · exact il hl hb ⟨hv.1,w⟩ hh
    · exact ir hr hb ⟨w,hv.2⟩ hh
  | cutH l r il ir =>
    simp only [Tree.check,Bool.and_eq_true] at hc
    obtain ⟨hl,hr⟩ := hc
    rcases le_total h (↑((j.h+j.H)/2):ℝ) with w|w
    · exact il hl hb hv ⟨hh.1,w⟩
    · exact ir hr hb hv ⟨w,hh.2⟩

theorem domain_point {cap : Bool} {B V h : ℝ}
    (lb : 0.33 ≤ B) (ub : B ≤ 2.4) (lv : 0 ≤ V) (lh : 0 ≤ h)
    (q : if cap then V ≤ 3*0.0027809 ∧ h=0 else V ≤ 0.268 ∧ h ≤ 0.268) :
    let j := domain cap
    (scale:ℝ)*B ∈ Set.Icc (j.b:ℝ) j.B ∧ (scale:ℝ)*V ∈ Set.Icc (j.v:ℝ) j.V ∧
      (scale:ℝ)*h ∈ Set.Icc (j.h:ℝ) j.H := by
  cases cap <;> norm_num [domain,scale,lowCap,Set.mem_Icc] at * <;>
    obtain ⟨u,r⟩ := q
  all_goals repeat' apply And.intro
  all_goals linarith

end
end Birrell.Decode.Cross
