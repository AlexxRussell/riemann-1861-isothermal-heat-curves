module

public import Heat.Helmholtz.InputsChart

@[expose] public section

/-! A child chart remains a chart of the original data after forgetting auxiliary coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {v : Fin (n+1) → K} {e : Test K (n+1)}

def child (a : K → Batch p) (l : Fin 3) (v : Fin (n+1) → K) (e : Test K (n+1)) :=
  extent (reduced a l v e) l v e.order

lemma Determined.child (h : Determined a l v) (e : Test K (n+1)) :
    Determined (Parametric.child a l v e) l e.remaining :=
  (active a l v e).promote (h.pullback _)

def rise (C : Chart (child a l v e) l n) : Chart a l (n+1) where
  Space := C.Space
  source := Subtype.val ∘ C.source
  State := C.State
  s := C.s
  old := C.old ∘ Sum.inl
  same j := C.same (.inl j)
  count := C.count
  bound := C.bound.trans n.le_succ
  b := C.b
  rule := C.rule
  records := C.records
  tests := C.tests
  criterion := C.criterion

lemma rise_covers (C : Chart (child a l v e) l n) {z : Family a l v e}
    (h : C.Covers z) : (rise C).Covers z.val := by
  obtain ⟨w,rfl,hw⟩ := h
  exact ⟨w,rfl,hw⟩

lemma clean_child {Z : Finset (Poly (K × ℕ))}
    (h : Clean a l Z x) (hx : Regular a l v e x)
    (U : Finset (Poly (Prefix K (n+1) e.order × ℕ)))
    (hu : ∀ q ∈ U, indexPoly (further v e.order) q ∈ Z) :
    Clean (child a l v e) l U ⟨x,hx⟩ := by
  intro q hq
  have hh := h _ (hu q hq)
  rw [indexPoly_eval,←data_extent] at hh
  rw [child,reduced,pull_extent,pull_data,←map_applyAt]
  exact hh

end Parametric

end Heat.Helmholtz.Rational
