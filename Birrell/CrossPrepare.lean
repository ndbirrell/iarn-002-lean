module

public import Birrell.CrossLink
public import Birrell.CrossReal
public import Birrell.CrossLoss
public import Birrell.CrossRoot

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {B V U e s t u v : ℝ} {ν : Budget}

/-- A physical tuple with the proposed cyclic Gram matrix and both optimal
readouts. The parameters s,t and u,v describe the two coupled columns. -/
theorem prepare (ha : 0 < 3-B-V) (hb : 0 < B) (hv : 0 ≤ V) (va : V ≤ 3-B-V)
    (vb : V ≤ B) (hs : s^2+t^2=B) (hu : u^2+v^2=1) (hl : s*u+t*v=U)
    (hm : (V+t^2+v^2)/4=e)
    (hc : ν = .cap → (V+t^2)/3=e ∧ v^2=e) :
    ∃ c : Choice ν e, fullGram c.z.1 = gram3 (point B V U) ∧
      pureScore c.z.1 c.z.2.1 = score3 (point B V U) ∧ loss c.z = loss3 (3-B-V) B V ∧
      (ν = .cap → ∀ i, 1 - (J*letters4 c.z.1 i).trace.re = e) ∧
      1-(J*letters4 c.z.1 3).trace.re = v^2 := by
  obtain ⟨W,hw,g,cost,four,last⟩ := fourier_plane ha.le hv hs hu hl
  change fullGram W = gram3 (point B V U) at g
  obtain ⟨ea,eb,ev,_⟩ := modes B V U
  obtain ⟨D,d,h,l⟩ := loss_attained g ea eb ev ha hb hv va vb
  choose O ho using column_sign W
  have w : pureScore W O=score3 (point B V U) := by
    rw [score3,← g,raw_as_bias,pureScore]
    have f : response (pureLetters W) O=bias W := funext (fun j => (ho j).optimal)
    rw [f]
  have cc (he : ν = .cap) (i : Fin 4) : 1-(J*letters4 W i).trace.re = e := by
    by_cases hi : i=3
    · rw [hi,last,(hc he).2]
    · rw [four i hi,(hc he).1]
  exact ⟨⟨(W,O,D),⟨hw,fun j => (ho j).observable,d⟩,h,by
    change cyclic (fullGram W);rw [g];exact cyclic_chart _,cost.trans hm,fun he i => (cc he i).le⟩,
    g,w,l,cc,last⟩

theorem prepare_mean (ha : 0 < 3-B-V) (hb : 0 < B) (hv : 0 ≤ V) (va : V ≤ 3-B-V)
    (vb : V ≤ B) (h0 : V ≤ 4*e) (hB : 4*e-V < B) (h1 : 4*e-V < 1) :
    let p := point B V (meanLink B (4*e-V))
    ∃ c : Choice .mean e, fullGram c.z.1 = gram3 p ∧
      c.value (1/5) = score3 p - loss3 (3-B-V) B V/5 ∧
      1-(J*letters4 c.z.1 3).trace.re = (4*e-V)*(B-(4*e-V))/(B+1-2*(4*e-V)) := by
  obtain ⟨s,t,u,v,hs,hu,hl,hm,hf⟩ := mean_pair (sub_nonneg.mpr h0) hB h1
  obtain ⟨c,g,w,l,_,last⟩ := prepare (ν:=.mean) (e:=e) ha hb hv va vb hs hu hl
    (by linarith) (by simp)
  exact ⟨c,g,by rw [Choice.value,w,l];ring,last.trans hf⟩

theorem prepare_cap (ha : 0 < 3-B-V) (hb : 0 < B) (hv : 0 ≤ V) (va : V ≤ 3-B-V)
    (vb : V ≤ B) (he : 0 ≤ e) (h1 : e ≤ 1) (h0 : V ≤ 3*e) (hB : 3*e-V ≤ B) :
    let p := point B V (capLink B (3*e-V) e)
    ∃ c : Choice .cap e, fullGram c.z.1 = gram3 p ∧
      c.value (1/5) = score3 p - loss3 (3-B-V) B V/5 ∧
      ∀ i, 1-(J*letters4 c.z.1 i).trace.re = e := by
  obtain ⟨s,t,u,v,hs,hu,hl,hm,hf⟩ := cap_pair (sub_nonneg.mpr h0) hB he h1
  obtain ⟨c,g,w,l,f,_⟩ := prepare (ν:=.cap) (e:=e) ha hb hv va vb hs hu hl
    (by linarith) (by intro;exact ⟨by linarith,hf⟩)
  exact ⟨c,g,by rw [Choice.value,w,l];ring,f rfl⟩

end
end Birrell.Decode.Cross
