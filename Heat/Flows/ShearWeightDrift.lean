module

public import Heat.Flows.ShearWeightSlice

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
def drive (S : Frame K) (x o : K) :=
  pot S x/x^3-o*x*(v S x+4*u S x)+(o^2-D S o)*x^5

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma vprofile {l m n o : K} (P : Profile S x l m n o) :
    v S x = -3*l*x-2*m*x^2+(p S x+n-2*n)*x^3 := by
  rw [h.transform,P.velocity]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,h.power_E,h.ex,
    P.cl.fixed,P.cm.fixed,P.cn.fixed,P.co.fixed]
  push_cast
  ring

omit [CharZero K] in
lemma drive_eq (o : K) :
    pot S x = x^3*(drive S x o+o*x*(v S x+4*u S x)-(o^2-D S o)*x^5) := by
  have hn := h.nz
  rw [drive]
  field_simp
  ring

lemma slice_eq {p : Slice K} {t : K} (hp : p.Fixed S)
    (hs : Solution S x (p.eval x) t) :
    t = x^4*(D S (D S p.a)+x*D S (D S p.b))+
      (v S x+2*u S x)*(D S p.a+x*D S p.b)+2*u S x*(x*D S p.b)+pot S x/x^3*p.b := by
  have he := hs.relation
  rw [h.ddy,h.dy,h.dey hp,h.ey hp] at he
  have hn := h.nz
  linear_combination (norm := (field_simp; ring)) he/x^4

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
