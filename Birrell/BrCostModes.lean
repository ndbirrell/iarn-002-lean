module

public import Birrell.CurvBranch

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4
namespace Cost
set_option maxHeartbeats 2800000

def d : ℝ := Real.sqrt 3
theorem dsq : d^2=3 := Real.sq_sqrt (by norm_num)

theorem dsq' : (d:ℂ)^2=3 := by exact_mod_cast dsq

def base : Mat :=
  !![(d:ℂ)/3,d/3,d/3,0;
    -d/6-Complex.I/2,-d/6+Complex.I/2,d/3,0;
    -d/6+Complex.I/2,-d/6-Complex.I/2,d/3,0;
    0,0,0,1]

theorem base_unitary : base ∈ unitary Mat := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change base*baseᴴ = 1
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,base,map_ofNat]
  all_goals ring_nf
  all_goals simp only [dsq',Complex.I_sq]
  all_goals ring

def cyclicMat (u X Y R v : ℝ) : Mat :=
  !![u, (X:ℂ)+Y*Complex.I, (X:ℂ)-Y*Complex.I,R;
     (X:ℂ)-Y*Complex.I,u, (X:ℂ)+Y*Complex.I,R;
     (X:ℂ)+Y*Complex.I,(X:ℂ)-Y*Complex.I,u,R;
     R,R,R,v]

def block (l m u v w : ℝ) : Mat :=
  !![l,0,0,0;0,m,0,0;0,0,u,w;0,0,w,v]

theorem transform (u X Y R v : ℝ) : cyclicMat u X Y R v * base =
    base * block (u-X+d*Y) (u-X-d*Y) (u+2*X) v (d*R) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,base,cyclicMat,block]
  all_goals ring_nf
  all_goals simp only [dsq',Complex.I_sq]
  all_goals ring

end Cost
end
end Birrell.Decode
