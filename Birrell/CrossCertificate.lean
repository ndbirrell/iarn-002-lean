module

public import Birrell.CrossTree
public import Birrell.CrossInterp
public import Birrell.CrossMajor
public import Birrell.CrossScale
public import Birrell.CrossCapData
public import Birrell.CrossMeanData

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


set_option maxHeartbeats 1300000

variable {B V h U : ℝ} {cap : Bool} {o : Line}

theorem vertex_bound {j : Box} (hc : o.box cap j = true)
    (cu : o.cu < 0) (wp : 0 < o.w)
    (hb : (scale:ℝ)*B ∈ Set.Icc (j.b:ℝ) j.B)
    (hv : (scale:ℝ)*V ∈ Set.Icc (j.v:ℝ) j.V)
    (hh : (scale:ℝ)*h ∈ Set.Icc (j.h:ℝ) j.H)
    (hr : if cap then V ≤ 3*0.0027809 ∧ h=0 ∧ capLink B (3*0.0027809-V) 0.0027809 ≤ U
      else V ≤ 0.268 ∧ h ≤ 0.268 ∧ meanLink B h ≤ U) :
    o.rAmount cap (scale*B) (scale*V) (scale*h) ≤
      -100000000*(o.cu:ℝ)*(scale*U) := by
  have hh' := interpolate o hc cu wp hb hv hh
  have cy : (o.cu:ℝ) < 0 := by exact_mod_cast cu
  have py : 0 < -100000000*(o.cu:ℝ) := by linarith
  cases cap
  · simp only [Bool.false_eq_true, ite_false] at hr hh'
    exact mean_check py hr.2.2 hh'
  · simp only [ite_true] at hr hh'
    exact cap_check py (by exact_mod_cast wp : (0:ℝ) < o.w) hr.1 hr.2.2 hh'

private theorem amount_eq (o : Line) (cap : Bool) (B V h : ℝ) :
    o.rAmount cap (scale*B) (scale*V) (scale*h) =
    100000000*(scale:ℝ)*
      (o.ca*(3-B-V)+o.cb*B+o.cv*V+(o.cd:ℝ) -
        o.den*(0.78867508-1/2-(if cap then 0 else 1.413396*(0.0027489-(V+h)/4)))) := by
  cases cap <;> simp only [Line.rAmount,rDebit,mean_number,Bool.false_eq_true,ite_true,ite_false] <;> ring

private theorem combine {score : ℝ} (d : 0 < o.den)
    (ma : (o.den:ℝ)*(score-1/2) ≤ o.ca*(3-B-V)+o.cb*B+o.cv*V+o.cu*U+(o.cd:ℝ))
    (ve : o.rAmount cap (scale*B) (scale*V) (scale*h) ≤
      -100000000*(o.cu:ℝ)*(scale*U)) :
    score + (if cap then 0 else 1.413396*(0.0027489-(V+h)/4)) ≤ 0.78867508 := by
  rw [amount_eq] at ve
  have dh : (0:ℝ) < o.den := by exact_mod_cast d
  have sc := positive_scale
  apply le_of_mul_le_mul_left _ (mul_pos sc dh)
  linarith only [ve,mul_le_mul_of_nonneg_left ma sc.le]

/-- The certificate checks inclusion of every point of the specified rectangle.
All measurements and seeds are handled separately in CrossDomain. -/
theorem sound {t : Tree} (valid : t.check cap (domain cap) = true) : Covered cap := by
  intro B V U h W g lb ub lv la lh hr
  have r : if cap then V ≤ 3*0.0027809 ∧ h=0 else V ≤ 0.268 ∧ h ≤ 0.268 := by
    split at hr <;> split <;> first | exact ⟨hr.1,hr.2.1⟩ | contradiction
  obtain ⟨hb,hv,hh⟩ := domain_point lb ub lv lh r
  obtain ⟨p,k,v,box,b,x,y⟩ := lookup valid hb hv hh
  obtain ⟨d,cu,wp,m⟩ := majorant p v g (by linarith) lv la
  exact combine d m (vertex_bound box cu wp b x y hr)

theorem mean_rectangle : Covered false := sound mean_checked

theorem cap_rectangle : Covered true := sound cap_checked

end
end Birrell.Decode.Cross
