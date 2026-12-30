module

public import Heat.Flows.ConnectionSecond

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection

variable {R : Type} [CommRing R]


structure Pair (R : Type) where
  da : R
  db : R
  dc : R
  dd : R
  la : R
  lb : R
  lc : R
  ld : R
  k : R
  z : R

namespace Pair
variable (L : Pair R)

def resultant := L.la^2 - L.la*L.lb*L.db + L.da*L.lb^2
def Good := L.k * L.resultant = 1
def r := L.k * (L.la - L.lb * L.db)
def s := L.k * (L.lb * L.da)
def residual : Four R := L.z • unitRow R 0 - L.lc • unitRow R 1 - L.ld • unitRow R 2
def xx := L.r • L.residual + L.lb • unitRow R 3
def xy := L.s • L.residual - L.la • unitRow R 3
def yy := -(L.da • L.xx + L.db • L.xy + L.dc • unitRow R 1 + L.dd • unitRow R 2)
def hess : Second R := ⟨L.xx,L.xy,L.yy⟩

lemma bezout (h : L.Good) : L.la*L.r + L.lb*L.s = 1 := by
  calc
    _ = L.k * L.resultant := by unfold r s resultant; ring
    _ = _ := h

lemma spectral (h : L.Good) :
    L.la • L.xx + L.lb • L.xy + L.lc • unitRow R 1 + L.ld • unitRow R 2 =
      L.z • unitRow R 0 := by
  calc
    _ = (L.la*L.r + L.lb*L.s) • L.residual + L.lc • unitRow R 1 + L.ld • unitRow R 2 := by
      unfold xx xy
      module
    _ = _ := by rw [L.bezout h,one_smul];unfold residual;abel

lemma last_xx : L.xx 3 = L.lb := by simp [xx,residual,unitRow]
lemma last_xy : L.xy 3 = -L.la := by simp [xy,residual,unitRow]
lemma last_yy : L.yy 3 = -L.da * L.lb + L.db * L.la := by
  simp [yy,last_xx,last_xy,unitRow]
  ring

lemma det : L.hess.det = L.resultant := by
  change (-L.xy 3)^2 + L.xx 3 * (-L.yy 3) = _
  rw [last_xy,last_xx,last_yy]
  unfold resultant
  ring

end Pair


end Connection
end Field
end Spectral
end Heat.Flows
