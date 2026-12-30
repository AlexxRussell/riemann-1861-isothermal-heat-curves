module

public import Heat.Flows.FrobeniusSquare

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {x y : ℝ} {A B : ℝ → ℝ → E →L[ℝ] E}

variable {Ay Bx : ℝ → ℝ → E →L[ℝ] E}
lemma pass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] E) {w : ℝ → V} {z : V} (h : HasDerivAt w z y) :
    HasDerivAt (fun t => L (w t)) (L z) y := L.hasFDerivAt.comp_hasDerivAt y h

namespace Square
variable (h : Square J K A B Ay Bx) {f : ℝ → J.space E}
include h


lemma value (hx : x ∈ J.whole) (hy : y ∈ K.inner)
    (he : HasDerivAt f (J.lift (h.vertical.path y) (f y)) y) :
    HasDerivAt (fun t => J.get x (f t)) (B x y (J.get x (f y))) y := by
  have hd := pass (V := ↥(J.space E)) (w := f) (J.get x) he
  rw [J.product,h.vertical.value_at hx (K.inner_subset hy)] at hd
  exact hd

lemma slope (hx : x ∈ J.whole) (hy : y ∈ K.inner)
    (he : HasDerivAt f (J.lift (h.vertical.path y) (f y)) y) :
    HasDerivAt (fun t => J.slope x (f t))
      (Bx x y (J.get x (f y)) + B x y (J.slope x (f y))) y := by
  have hd := pass (V := ↥(J.space E)) (w := f) (J.slope x) he
  rw [J.product_rule,h.vertical.value_at hx (K.inner_subset hy),
    h.vertical.slope_at hx (K.inner_subset hy)] at hd
  exact hd

lemma defect (hx : x ∈ J.inner) (hy : y ∈ K.inner)
    (he : HasDerivAt f (J.lift (h.vertical.path y) (f y)) y)
    (hk : Compatible A B Ay Bx x y (J.get x (f y))) :
    HasDerivAt (fun t => J.slope x (f t) - A x t (J.get x (f t)))
      (B x y (J.slope x (f y) - A x y (J.get x (f y)))) y := by
  have hp := J.inner_subset hx
  apply ((h.slope hp hy he).sub
    ((h.horizontal.deriv x hp y hy).clm_apply (h.value hp hy he))).congr_deriv
  unfold Compatible at hk
  rw [map_sub,← hk]
  abel

theorem propagate (hx : x ∈ J.inner) (hy : y ∈ K.inner)
    (he : ∀ t ∈ K.inner, HasDerivAt f (J.lift (h.vertical.path t) (f t)) t)
    (hk : ∀ t ∈ K.inner, Compatible A B Ay Bx x t (J.get x (f t)))
    (h₀ : J.slope x (f y) = A x y (J.get x (f y))) :
    ∀ t ∈ K.inner, J.slope x (f t) = A x t (J.get x (f t)) := by
  let w := fun t => J.slope x (f t) - A x t (J.get x (f t))
  have hz (t : ℝ) (_ : t ∈ K.inner) :
      HasDerivAt (fun _ => (0:E)) (B x t 0) t := by
    rw [map_zero]
    exact hasDerivAt_const _ _
  have hu := K.unique (f := w) (h.vert (J.inner_subset hx)) hy
    (fun t ht => h.defect hx ht (he t ht) (hk t ht)) hz (sub_eq_zero.mpr h₀)
  exact fun _ ht => sub_eq_zero.mp (hu ht)

end Square
end Frobenius
end Heat.Flows
