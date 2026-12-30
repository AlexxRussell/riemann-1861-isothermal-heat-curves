module

public import Heat.Helmholtz.DriveForward

@[expose] public section

/-! The driven polynomial system enforces the control and reciprocal identities exactly. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Drive
open Null (germs)
open Line (evaluate)
open Ray (Univariate Plane Slab Aux Rule)
open Realize (ringAt)
variable {K : Type} {L : Rule K} {l : Fin 3} {y : K → ℝ}
  {c : Bool → germs 0} {Y Z : Aux K → germs 0}


lemma parallel {r t : germs 0} (hr : Univariate l r) (ht : Univariate l t)
    (h₀ : evaluate 0 r = evaluate 0 t)
    (hd : (ringAt 0).D l r = (ringAt 0).D l t) : r = t := by
  apply hr.equal ht
  rintro (_|n)
  · exact h₀
  exact congrArg (fun u => evaluate 0 ((Ray.ordinary 0 l).act^[n] u)) hd

lemma Follows.rates (h : Follows L l y c Y) : Rates L l c Y := fun a => h.deriv (.inl a)

lemma Follows.inverse (h : Follows L l y c Y) (hr : Ready L l y c) (i j) :
    applyAt (Y ∘ Sum.inl) (L.den i j) * Y (.inr (i,j)) = 1 := by
  apply Driven.inverse (Driven.univariate_poly (z:=Y ∘ Sum.inl) (fun a => h.line (.inl a)) _) (h.line _)
  · have he : evaluate 0 ∘ (Y ∘ Sum.inl) = initial l y c := funext fun a => h.start (.inl a)
    rw [map_applyAt,he,h.start]
    exact mul_inv_cancel₀ (hr.2 i j)
  exact (h.deriv (.inr (i,j))).trans (h.rates.inv i j)

lemma Follows.lift (h : Follows L l y c Y) (hr : Ready L l y c) : Lift L l y c Y := by
  refine ⟨h.line,fun j => h.start (core j),?_,?_,h.inverse hr,?_⟩
  · intro b
    apply parallel (h.line _) (hr.1 b) (h.start _)
    have he := h.rates (.inl (.inr b))
    rw [rate,applyAt_X] at he
    exact he
  · intro b
    apply parallel (h.line _) (hr.1 b).next (h.start _)
    have he := h.rates (.inr b)
    rw [rate,applyAt_X] at he
    exact he
  exact fun j => (h.rates (.inl (.inl j))).trans (rate_core L l c Y j)

theorem unique_line [Fintype K] :
    Ready L l y c ↔ ∃! Y, Lift L l y c Y := by
  constructor
  · intro hr
    obtain ⟨Y,hY,_⟩ := Driven.solve (evolution L l) (seed L l y c) (forcing_line hr.1)
    have hy := Follows.lift hY hr
    exact ⟨Y,hy,fun _ hz => hz.unique hy⟩
  rintro ⟨Y,h,_⟩
  exact h.ready

end Drive

end Heat.Helmholtz.Rational
