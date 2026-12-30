module

public import Heat.Flows.TranslationPlaneGerms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz
open Heat.Helmholtz.Null (Frac germ)
open Moving.Spatial (space)
variable {o : Point} {x y z u v : Frac o}

structure Log (y z : Frac o) : Prop where
  nonzero : y ≠ 0
  x : Null.X y = y*Null.X z
  ycoord : Null.Y y = y*Null.Y z
  zcoord : Null.Z y = 0
  fixed : Null.Z z = 0

namespace Log
variable (h : Log y z)
include h

lemma tangent (x u : Frac o) : Null.T x y u = y*Null.T x z u := by
  rw [Null.T,Null.T,Null.Jac,Null.Jac,h.x,h.ycoord,h.zcoord,h.fixed]
  ring

lemma scale (x : Frac o) : Null.T x z y = 0 := by
  rw [Null.T,h.x,h.ycoord,h.zcoord,h.fixed]
  ring

lemma inner (x : Frac o) : Null.G x y = y*Null.G x z := by
  rw [Null.G,Null.G,h.x,h.ycoord,h.zcoord,h.fixed]
  ring

lemma basic (hb : Null.T x z (Null.G x z) = 0) :
    Null.T x y (Null.G x y) = 0 := by
  rw [h.tangent,h.inner,Null.T_mul,h.scale,hb];ring

lemma varies (hv : Null.T x z (Null.G z z) ≠ 0) :
    Null.T x y (Null.G y y) ≠ 0 := by
  have he : Null.G y y = y^2*Null.G z z := by
    rw [Null.G,Null.G,h.x,h.ycoord,h.zcoord,h.fixed];ring
  rw [h.tangent,he,Null.T_mul,Null.T_sq,h.scale,mul_zero,zero_mul,zero_add]
  exact mul_ne_zero h.nonzero (mul_ne_zero (pow_ne_zero _ h.nonzero) hv)

end Log
end Spatial

end TranslationODE
end Heat.Flows
