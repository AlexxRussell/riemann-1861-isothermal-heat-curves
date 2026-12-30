module

public import Heat.Flows.TranslationPlaneCoordinate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Plane
variable {P : Plane K} [CharZero K]
variable (h : P.Height r)
include h

lemma Height.cyclic (H : P.frame.Geometry)
    (hf : P.F r P.scale f = 0) (hg : P.F r P.scale (P.lap f) = 0)
    (hk : P.F r P.scale (P.lap (P.lap f)) = 0)
    (hl : P.F r P.scale (P.lap (P.lap (P.lap f))) = 0)
    (hi : P.F f (P.lap f) b ≠ 0) :
    P.frame.c ≠ 0 ∧ ((P.frame.v = 0 ∧ P.frame.w = 0) ∨
      (P.frame.v = -P.frame.c ∧ P.frame.u = -P.frame.c ∧ P.frame.w = P.frame.c^2)) := by
  have he : P.frame.lap = P.lap := funext h.laplacian
  have ht : P.turn ≠ 0 := H.transverse
  have hf' := (h.basic ht f).mp hf
  have hg' := (h.basic ht _).mp hg
  rw [← he] at hg'
  refine H.classify hf' hg' ?_ ?_ (h.independent (b := b) H hf' hg' ?_)
  · rw [he]; exact (h.basic ht _).mp hk
  · rw [he]; exact (h.basic ht _).mp hl
  · rw [he]; exact hi

omit [CharZero K] in
lemma Height.product
    (hx : P.X P.scale = P.scale*P.X g) (hy : P.Y P.scale = P.scale*P.Y g) (hz : P.Z g = 0) :
    P.G r g = P.scale^2*P.frame.u := by
  have hh := h.mix
  rw [G,hx,hy,h.fixed] at hh
  change P.G r g = P.scale^2*(P.B/P.scale)
  rw [G,hz]
  apply mul_left_cancel₀ h.scale_ne
  rw [show P.scale*(P.scale^2*(P.B/P.scale)) = P.scale^2*P.B by
    have hs := h.scale_ne
    field_simp]
  linear_combination hh

omit [CharZero K] in
lemma Height.normalized : P.lap r = P.scale^2*P.frame.v := by
  rw [h.drift]
  change _ = P.scale^2*((P.B+P.curvature)/P.scale)
  have hs := h.scale_ne
  field_simp

end Plane

end TranslationODE
end Heat.Flows
