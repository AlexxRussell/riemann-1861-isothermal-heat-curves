module

public import Heat.Helmholtz.InputsForward

@[expose] public section

/-! Every analytic input with nonzero initial denominators has a unique analytic axial lift. -/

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
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

variable {L : Rule K n} {b : Fin n → K} {y : K → ℝ}
  {c : Fin n → germs 0} {Y Z : Aux K n → germs 0}

lemma Follows.rates (h : Follows L l y c Y) : Rates L l c Y := fun a => h.deriv (.inl a)

lemma Follows.inverse (h : Follows L l y c Y) (hr : Ready L l y c) (i j) :
    applyAt (Y ∘ Sum.inl) (L.den i j) * Y (.inr (i,j)) = 1 := by
  apply Driven.inverse (Driven.univariate_poly (z:=Y ∘ Sum.inl) (fun a => h.line (.inl a)) _) (h.line _)
  · have he : evaluate 0 ∘ (Y ∘ Sum.inl) = initial y c := funext fun a => h.start (.inl a)
    rw [map_applyAt,he,h.start]
    exact mul_inv_cancel₀ (hr.2 i j)
  exact (h.deriv (.inr (i,j))).trans (h.rates.inv i j)

lemma Follows.lift (h : Follows L l y c Y) (hr : Ready L l y c) : Lift L l y c Y := by
  refine ⟨h.line,fun j => h.start (core j),?_,h.inverse hr,?_⟩
  · intro b
    apply Drive.parallel (h.line _) (hr.1 b) (h.start _)
    have he := h.rates (.inr b)
    rw [rate,applyAt_X] at he
    exact he
  exact fun j => (h.rates (.inl j)).trans (rate_core L l c Y j)

theorem unique_line [Fintype K] :
    Ready L l y c ↔ ∃! Y, Lift L l y c Y := by
  constructor
  · intro hr
    obtain ⟨Y,hY,_⟩ := Driven.solve (evolution L l) (seed L y c) (forcing_line hr.1)
    have hy := Follows.lift hY hr
    exact ⟨Y,hy,fun _ hz => hz.unique hy⟩
  rintro ⟨Y,h,_⟩
  exact h.ready

end Parametric

end Heat.Helmholtz.Rational
