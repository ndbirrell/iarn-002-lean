module

public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4

/-- The sign pattern (+,−,−,+) in the triple Fourier basis. -/
def signed : Mat :=
  !![-1/3,2/3,2/3,0; 2/3,-1/3,2/3,0; 2/3,2/3,-1/3,0; 0,0,0,1]

end
end Birrell.Decode.Cross
