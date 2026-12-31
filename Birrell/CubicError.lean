module

public import Birrell.CubicCompare
public import Birrell.CubicWeight
public import Birrell.CubicAmplitude

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-- Identity between the physical cost coordinate and the displacement
of the second entry of the cyclic triple under the mean budget. -/
theorem amplitude_linear (p : Triple) :
    p.2.1 - 1/2 = kappa*(critical-costFor .mean p)+off3 p := by
  have h : kappa*(critical-costFor .mean p)=mid3 p-1/2 := by
    rw [mean_mid,kappa,critical]
    field_simp
    ring
  rw [h]
  linarith only [(radial_coordinates p).1]

theorem amplitude_change_budget (v : Budget) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 contact,
      |amplitude p.1 p.2.1 - 3*(kappa*(critical-costFor v p)+off3 p)| ≤ K*‖p-contact‖^2 := by
  obtain ⟨A,a,f⟩ := amplitude_error
  obtain ⟨B,b,g⟩ := weight_error v
  have k := kappa_pos
  refine ⟨A+3*kappa*B,by positivity,?_⟩
  filter_upwards [f,g] with p hf hg
  rw [amplitude_linear] at hf
  rw [show amplitude p.1 p.2.1 - 3*(kappa*(critical-costFor v p)+off3 p) =
    (amplitude p.1 p.2.1 - 3*(kappa*(critical-costFor .mean p)+off3 p)) +
      3*kappa*(costFor v p-costFor .mean p) by ring,
    add_mul,mul_assoc (3*kappa)]
  apply (abs_add_le _ _).trans
  rw [abs_mul (3*kappa),abs_of_pos (by positivity : 0 < 3*kappa)]
  exact add_le_add hf (mul_le_mul_of_nonneg_left hg (by positivity))

/-- Joint pointwise bounds at a displacement δ and relative error ε. -/
structure CyclicBounds (v : Budget) (p : Triple) (δ ε : ℝ) : Prop where
  lower : (1-ε)*binaryForm v p.1 (off3 p) ≤ R (costFor v p)-score3 p
  upper : R (costFor v p)-score3 p ≤ (1+ε)*binaryForm v p.1 (off3 p)
  left : 3*(kappa*(δ*(1-ε))+off3 p) ≤ amplitude p.1 p.2.1
  right : amplitude p.1 p.2.1 ≤ 3*(kappa*(δ*(1+ε))+off3 p)

theorem cyclic_bounds {v : Budget} {p : Triple} {δ A B L M : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hd : 0 < δ)
    (ma : A*L ≤ M) (mb : B*L^2 ≤ 3*kappa*M)
    (cost : costFor v p=critical-δ)
    (dist : ‖p-contact‖ ≤ L*δ)
    (binary : |R (costFor v p)-score3 p-binaryForm v p.1 (off3 p)| ≤
      A*‖p-contact‖*binaryForm v p.1 (off3 p))
    (amp : |amplitude p.1 p.2.1 - 3*(kappa*(critical-costFor v p)+off3 p)| ≤ B*‖p-contact‖^2) :
    CyclicBounds v p δ (M*δ) := by
  have b : A * ‖p-contact‖ ≤ M*δ :=
    (mul_le_mul_of_nonneg_left dist ha.le).trans (by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right ma hd.le)
  have f : B * ‖p-contact‖^2 ≤ 3*kappa*M*δ^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dist 2) hb.le).trans (by
      rw [mul_pow,← mul_assoc];exact mul_le_mul_of_nonneg_right mb (sq_nonneg δ))
  rw [cost,sub_sub_cancel] at amp
  obtain ⟨l,u⟩ := abs_le.mp (binary.trans (mul_le_mul_of_nonneg_right b (binary_nonneg v _ _)))
  obtain ⟨w,r⟩ := abs_le.mp (amp.trans f)
  constructor <;> linarith only [l,u,w,r]

end
end Birrell.Decode
