module

public import Birrell.CurvBranch

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4
set_option maxHeartbeats 3500000


def biasP (p : Triple) := 4*(rawScore (chart (replicate3 p)) - 1/2)
def biasC (p : Triple) := 2-p.1^2-p.2.1^2-p.2.2^2
def biasK (p : Triple) :=
  2*(p.1^2+p.2.1^2-p.2.2^2)+2*p.1*(p.2.2^2-p.1^2+3*p.2.1^2)
def biasA (p : Triple) := ((1-p.1)^2-3*p.2.1^2)*(1+2*p.1-3*p.2.2^2)

def pairDiag : Mat := Matrix.diagonal ![1,1,-1,-1]

def cyclicSigned (p : Triple) := chart (replicate3 p) * pairDiag

theorem cyclicSigned_one (p : Triple) : (cyclicSigned p).trace = 0 := by
  norm_num [cyclicSigned,pairDiag,Matrix.trace,Fin.sum_univ_succ,mul_diagonal,chart_diag]

theorem cyclicSigned_two (p : Triple) :
    (cyclicSigned p * cyclicSigned p).trace = 2 * (biasC p : ℂ) := by
  simp only [cyclicSigned,pairDiag,Matrix.trace,diag_apply]
  simp only [Matrix.mul_apply,Fin.sum_univ_four,diagonal_apply]
  norm_num [chart,replicate3,biasC]
  ring_nf
  norm_num [Complex.I_sq]
  ring

theorem cyclicSigned_three (p : Triple) :
    (cyclicSigned p * cyclicSigned p * cyclicSigned p).trace = 3 * (biasK p : ℂ) := by
  simp only [cyclicSigned,pairDiag,Matrix.trace,diag_apply]
  simp only [Matrix.mul_apply,Fin.sum_univ_four,diagonal_apply]
  norm_num [chart,replicate3,biasK]
  ring_nf
  norm_num [Complex.I_sq]
  
theorem cyclicSigned_det (p : Triple) :
    (cyclicSigned p).det = (biasA p : ℂ) := by
  rw [cyclicSigned,det_mul,pairDiag,det_diagonal,det_succ_row_zero]
  norm_num [chart,replicate3,Fin.succAbove,Fin.sum_univ_succ,Fin.prod_univ_succ,Matrix.det_fin_three,biasA]
  ring_nf
  norm_num [Complex.I_sq]
  ring

end
end Birrell.Decode
