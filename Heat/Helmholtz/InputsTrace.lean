module

public import Heat.Helmholtz.InputsSolve

@[expose] public section

/-! The auxiliary states of any spatial realization satisfy the rational differential system. -/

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

open Ray (Quasi DataRing Extends restrictMap readings sectionAt restriction restrict_axis
  restrict_value data data_succ)
variable {T : Aux K n → germs o}
  {φ ψ : DataRing l (auxiliary L a l b) →+* germs o}
  {w : Aux K n × ℕ → ℝ} {hL : Records L a l b}

structure Tracks (L : Rule K n) (l : Fin 3) (b : Fin n → K) (T : Aux K n → germs o) : Prop where
  inputs : ∀ j, T (control K j) = Line.grad (T (core (b j))) l
  inverse : ∀ i j, applyAt (T ∘ Sum.inl) (L.den i j) * T (.inr (i,j)) = 1
  deriv : ∀ i j, Line.grad (T (core j)) i =
    T (.inr (i,j)) * applyAt (T ∘ Sum.inl) (L.num i j)

lemma tracks (hφ : Extends hL.quasi w φ) : Tracks L l b (sectionAt φ) := by
  have hs : ∀ j, Send hφ.transfer (joined a l b j) ((sectionAt φ ∘ Sum.inl) j) :=
    fun j => hφ.sends (.inl j)
  refine ⟨fun j => ?_,fun i j => ?_,fun i j => ?_⟩
  · exact (hφ.sends (control K j)).eq ((hφ.sends (core (b j))).grad l) rfl
  · exact ((Send.polynomial hs (L.den i j)).mul (hφ.sends (.inr (i,j)))).eq
      (Send.one _) (hL.inv i j)
  exact ((hφ.sends (core j)).grad i).eq
    ((hφ.sends (.inr (i,j))).mul (Send.polynomial hs (L.num i j))) (hL.rate i j)

def starts (T : Aux K n → germs o) : K → ℝ := fun j => evaluate o (T (core j))
def signals (l : Fin 3) (T : Aux K n → germs o) : Fin n → germs 0 :=
  fun j => restriction o l (T (control K j))

lemma Tracks.lift (h : Tracks L l b T) :
    Lift L l (starts T) (signals l T) (restriction o l ∘ T) := by
  refine ⟨fun _ => Ray.restrict_univariate _ _,fun _ => restrict_value _ _,fun _ => rfl,
    fun i j => ?_,fun j => ?_⟩
  · have he := congrArg (restriction o l) (h.inverse i j)
    rw [map_mul,map_applyAt,map_one] at he
    exact he
  have he := congrArg (restriction o l) (h.deriv l j)
  rw [map_mul,map_applyAt,←restrict_axis] at he
  exact he

end Parametric

end Heat.Helmholtz.Rational
