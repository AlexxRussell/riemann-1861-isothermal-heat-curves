module

public import Heat.Flows.ShearMinimalExponent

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
def side (S : Frame K) := (-2/S.h) • S.T

def scale (S : Frame K) (w α r : K) : Model K where
  H := w • S.R
  E := E S
  T := side S
  α := α
  r := r
  v := w*S.A
  g := w^2*S.L
  j := w^2*S.B*S.P/2
  z := w^2*S.O*S.h^2*S.z/4
  a := w*S.x
  b := w*S.β

lemma horizontal (S : Frame K) (w α r y : K) :
    (scale S w α r).H y = w*S.R y := rfl

lemma lateral (S : Frame K) (y : K) : side S y = -2/S.h*S.T y := rfl

structure Gauge (S : Frame K) (x w α r : K) : Prop extends Hyp S x where
  nw : w ≠ 0
  tw : S.T w = 0
  ew : E S w = α*w
  rw : S.R w = r-w*S.f
  flat : S.R S.h = S.h*S.A

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
