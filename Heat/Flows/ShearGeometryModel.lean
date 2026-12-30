module

public import Heat.Flows.ShearBalanceConstants

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional

namespace Geometry
/-- A common scaling of the two remaining exceptional cases. -/
structure Model (K : Type*) [Field K] where
  H : Derivation ℤ K K
  E : Derivation ℤ K K
  T : Derivation ℤ K K
  α : K
  r : K
  v : K
  g : K
  j : K
  z : K
  a : K
  b : K

namespace Model
variable (P : Model K)

def δ := 2*P.r+P.v
def κ := (P.E P.v+(2-P.α)*P.v)/2
def c := P.E P.z/2
def d := P.T P.z/2
def L := P.g-P.z
def M := -P.α*P.z+2*(P.c+P.j)
def R := (P.H P.g-P.δ*P.z-2*(P.r-P.v)*P.L)/4+(P.α*P.z-P.j/2)*P.a
def U := P.R-P.a*P.c

lemma ez [CharZero K] : P.E P.z = 2*P.c := by rw [c]; ring
lemma tz [CharZero K] : P.T P.z = 2*P.d := by rw [d]; ring

end Model

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
