module

public import Heat.Flows.DevelopableLaplacian

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable {T δ : Derivation ℤ K K} {z x y a b c d e f u v : K}

lemma combination (ha : δ a = 0) (hb : δ b = 0)
    (hx : δ (δ x) = 0) (hy : δ (δ y) = 0) :
    δ (δ (a*x-b*y)) = 0 := by
  simp [Derivation.leibniz,ha,hb,hx,hy]

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

lemma eliminate {r : K}
    (hx : F.δ (F.δ x) = 0) (hy : F.δ (F.δ y) = 0)
    (hu : F.δ (F.δ (F.lap r x)) = 0) (hv : F.δ (F.δ (F.lap r y)) = 0) :
    test F.δ (F.G*(F.δ y*F.D x-F.δ x*F.D y)+
      2*F.B*F.δ (F.δ y*F.D x-F.δ x*F.D y)) = 0 := by
  have he : F.G*(F.δ y*F.D x-F.δ x*F.D y)+2*F.B*F.δ (F.δ y*F.D x-F.δ x*F.D y) =
      (F.δ y*F.lap r x-F.δ x*F.lap r y)-
        (1+1/F.s^2)*(F.δ y*F.D (F.D x)-F.δ x*F.D (F.D y)) := by
    rw [h.expanded _ hx,h.expanded _ hy,map_sub,Derivation.leibniz,Derivation.leibniz,
      hx,hy,h.commute,h.commute]
    simp only [smul_eq_mul]
    ring
  rw [he,test_sub,test_affine (combination hy hx hu hv),
    test_g h.ds (combination hy hx (h.affine (h.affine hx)) (h.affine (h.affine hy))),sub_zero]

end Laws

end Developable
end Moving
end Heat.Flows
