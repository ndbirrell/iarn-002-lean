module

public import Birrell.CrossCheck
public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
noncomputable section

set_option maxHeartbeats 2500000

def rDebit (cap : Bool) (v h : ℝ) : ℝ :=
  if cap then 0 else 35334900*(4*(lowMean:ℝ)-v-h)

def Line.rAmount (o : Line) (cap : Bool) (b v h : ℝ) :=
  100000000*((o.ca:ℝ)*(3*(scale:ℝ)-b-v)+o.cb*b+o.cv*v+o.cd*(scale:ℝ)) -
    o.den*(28867508*(scale:ℝ)-rDebit cap v h)

private def cone (x y m n : ℝ) : Prop :=
  0 ≤ m ∧ 0 ≤ n ∧ x ≤ y*Real.sqrt (m*n)

private theorem radical_cone {x y m n : Int} (hy : 0 ≤ y) (h : radical x y m n = true) :
    cone (x:ℝ) (y:ℝ) (m:ℝ) (n:ℝ) := by
  simp only [radical,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,hn⟩,hx⟩ := h
  have mm : 0 ≤ (m:ℝ) := by exact_mod_cast hm
  have nn : 0 ≤ (n:ℝ) := by exact_mod_cast hn
  have yy : 0 ≤ (y:ℝ) := by exact_mod_cast hy
  refine ⟨mm,nn,?_⟩
  rcases hx with hx|hx
  · exact le_trans (by exact_mod_cast hx : (x:ℝ) ≤ 0) (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg mm nn),sq,sq]
    exact_mod_cast hx

private theorem gm_add {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a*b)+Real.sqrt (c*d) ≤ Real.sqrt ((a+c)*(b+d)) := by
  have f : Real.sqrt (a*b)*Real.sqrt (c*d) =
      Real.sqrt (a*d)*Real.sqrt (b*c) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hb),← Real.sqrt_mul (mul_nonneg ha hd)]
    congr 1; ring
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (mul_nonneg ha hb),
    Real.sq_sqrt (mul_nonneg hc hd), mul_assoc, f]
  have h := sq_nonneg (Real.sqrt (a*d)-Real.sqrt (b*c))
  rw [sub_sq,Real.sq_sqrt (mul_nonneg ha hd),Real.sq_sqrt (mul_nonneg hb hc)] at h
  linarith

private theorem cone_scale {x y m n a : ℝ} (p : cone x y m n) (ha : 0 ≤ a) :
    cone (a*x) y (a*m) (a*n) := by
  refine ⟨mul_nonneg ha p.1, mul_nonneg ha p.2.1,?_⟩
  rw [show a*m*(a*n) = a^2*(m*n) by ring, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha, mul_left_comm]
  exact mul_le_mul_of_nonneg_left p.2.2 ha

private def mix (t x y : ℝ) := (1-t)*x+t*y

private theorem cone_mix {x y m n X M N t : ℝ} (hy : 0 ≤ y) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p : cone x y m n) (q : cone X y M N) :
    cone (mix t x X) y (mix t m M) (mix t n N) := by
  obtain ⟨a,b,c⟩ := cone_scale p (sub_nonneg.mpr ht.2)
  obtain ⟨d,e,f⟩ := cone_scale q ht.1
  refine ⟨add_nonneg a d,add_nonneg b e,(add_le_add c f).trans ?_⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (gm_add a b d e) hy

private def validAt (o : Line) (cap : Bool) (b v h : ℝ) : Prop :=
  let x := o.rAmount cap b v h
  let y := -100000000*(o.cu:ℝ)
  let z := 2*(o.w:ℝ)*(unitD:ℝ)
  if cap then cone (x*z + y*((lowCap:ℝ)*(o.w:ℝ)^2 + (3*(lowCap:ℝ)-v)*(unitD:ℝ)^2))
              (y*z) (b+v-3*(lowCap:ℝ)) ((scale:ℝ)-lowCap)
  else cone x y (b-h) ((scale:ℝ)-h)

variable {o : Line} {cap : Bool}

private theorem vertex_sound {b v h : Int} (cu : o.cu < 0) (wp : 0 < o.w)
    (hp : o.vertex cap b v h = true) : validAt o cap b v h := by
  have hy : 0 ≤ -100000000*o.cu := mul_nonneg_of_nonpos_of_nonpos (by decide) cu.le
  have hz : 0 ≤ 2*o.w*unitD := mul_nonneg (by positivity) (by decide)
  cases cap
  · have hc := radical_cone (x := o.amount false b v h) (m:=b-h) (n:=scale-h) hy hp
    push_cast [Line.amount,debit] at hc
    simpa only [validAt,Line.rAmount,rDebit,Bool.false_eq_true,ite_false] using hc
  · have hc := radical_cone
      (x := o.amount true b v h * (2*o.w*unitD) +
        -100000000*o.cu*(lowCap*o.w^2+(3*lowCap-v)*unitD^2))
      (m:=b+v-3*lowCap) (n:=scale-lowCap) (mul_nonneg hy hz) hp
    push_cast [Line.amount,debit] at hc
    simpa only [validAt,Line.rAmount,rDebit,ite_true] using hc

private theorem valid_mix {b v h B V H t : ℝ} (cu : o.cu < 0) (wp : 0 < o.w)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p : validAt o cap b v h) (q : validAt o cap B V H) :
    validAt o cap (mix t b B) (mix t v V) (mix t h H) := by
  have hy : 0 ≤ -100000000*(o.cu:ℝ) :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num) (by exact_mod_cast cu.le)
  have hz : 0 ≤ 2*(o.w:ℝ)*(unitD:ℝ) :=
    mul_nonneg (by positivity) (by exact_mod_cast (show 0 ≤ unitD by decide))
  cases cap
  · simp only [validAt,Bool.false_eq_true,ite_false] at p q ⊢
    convert cone_mix hy ht p q using 1 <;>
      simp only [Line.rAmount,rDebit,Bool.false_eq_true,ite_false,mix] <;> ring
  · simp only [validAt,ite_true] at p q ⊢
    convert cone_mix (mul_nonneg hy hz) ht p q using 1 <;>
      simp only [Line.rAmount,rDebit,ite_true,mix] <;> ring

private theorem mix_exists {x l r : ℝ} (h : x ∈ Set.Icc l r) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, mix t l r = x := by
  rcases (h.1.trans h.2).eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [mix];linarith [h.1,h.2]⟩
  have a := sub_pos.mpr e
  refine ⟨(x-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr h.1) a.le,
    (div_le_one a).mpr (by linarith [h.2])⟩,?_⟩
  unfold mix
  field_simp
  ring

private theorem mix_self (t x : ℝ) : mix t x x = x := by unfold mix;ring

private theorem face_sound {j : Box} {h : Int} (cu : o.cu < 0) (wp : 0 < o.w)
    (hp : o.face cap j h = true) {b v : ℝ}
    (hb : b ∈ Set.Icc (j.b:ℝ) j.B) (hv : v ∈ Set.Icc (j.v:ℝ) j.V) :
    validAt o cap b v h := by
  simp only [Line.face,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨e,f⟩,g⟩,k⟩ := hp
  obtain ⟨u,hu,rfl⟩ := mix_exists hb
  obtain ⟨t,ht,rfl⟩ := mix_exists hv
  have a := valid_mix cu wp ht (vertex_sound cu wp e) (vertex_sound cu wp f)
  have d := valid_mix cu wp ht (vertex_sound cu wp g) (vertex_sound cu wp k)
  simp only [mix_self] at a d
  simpa only [mix_self] using valid_mix cu wp hu a d

/-- Each integer vertex test gives a bound throughout the real box.
The two factors under the square root are affine in the box coordinates.
Their geometric mean is concave, including at zero. -/
theorem interpolate (o : Line) {cap : Bool} {j : Box} (hc : o.box cap j = true)
    (cu : o.cu < 0) (wp : 0 < o.w) {b v h : ℝ}
    (hb : b ∈ Set.Icc (j.b:ℝ) j.B) (hv : v ∈ Set.Icc (j.v:ℝ) j.V)
    (hh : h ∈ Set.Icc (j.h:ℝ) j.H) :
    let x := o.rAmount cap b v h
    let y := -100000000*(o.cu:ℝ)
    let z := 2*(o.w:ℝ)*(unitD:ℝ)
    if cap then x*z + y*((lowCap:ℝ)*(o.w:ℝ)^2 + (3*(lowCap:ℝ)-v)*(unitD:ℝ)^2) ≤
      y*z*Real.sqrt ((b+v-3*(lowCap:ℝ))*((scale:ℝ)-lowCap))
    else x ≤ y*Real.sqrt ((b-h)*((scale:ℝ)-h)) := by
  simp only [Line.box,Bool.and_eq_true,Bool.or_eq_true] at hc
  have a := face_sound cu wp hc.1 hb hv
  cases cap
  · have d := face_sound cu wp (hc.2.resolve_left (by decide)) hb hv
    obtain ⟨t,ht,rfl⟩ := mix_exists hh
    have f := valid_mix cu wp ht a d
    simp only [mix_self,validAt,Bool.false_eq_true,ite_false] at f
    exact f.2.2
  · simp only [validAt,ite_true] at a
    exact a.2.2

end
end Birrell.Decode.Cross

