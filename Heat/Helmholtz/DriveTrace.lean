module

public import Heat.Helmholtz.DriveBack

@[expose] public section

/-! Every compatible spatial realization satisfies the rational differential identities on its line. -/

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

open Ray (Records auxiliary Quasi Test Result DataRing Extends restrictMap readings
  sectionAt restriction restrict_axis restrict_value prolong couple)
open Realize (Send)
variable {Ω : Type*} {p : Ω → Point} {a : K → Batch p} {u : Bool → Batch p} {o : Point}
  {T : Aux K → germs o} {φ ψ : DataRing l (auxiliary L a u l) →+* germs o}
  {w : Aux K × ℕ → ℝ} {hL : Records L a u l}


structure Tracks (L : Rule K) (l : Fin 3) (T : Aux K → germs o) : Prop where
  moves : ∀ b, T (speed K b) = Line.grad (T (control K b)) l
  inverse : ∀ i j, applyAt (T ∘ Sum.inl) (L.den i j) * T (.inr (i,j)) = 1
  deriv : ∀ j, Line.grad (T (core j)) l =
    T (.inr (l,.inl j)) * applyAt (T ∘ Sum.inl) (L.num l (.inl j))

lemma tracks (hφ : Extends hL.quasi w φ) : Tracks L l (sectionAt φ) := by
  have hs : ∀ j, Send hφ.transfer (prolong a u l j) ((sectionAt φ ∘ Sum.inl) j) :=
    fun j => hφ.sends (.inl j)
  refine ⟨fun b => ?_,fun i j => ?_,fun j => ?_⟩
  · exact (hφ.sends (speed K b)).eq ((hφ.sends (control K b)).grad l) rfl
  · exact ((Send.polynomial hs (L.den i j)).mul (hφ.sends (.inr (i,j)))).eq
      (Send.one _) (hL.inv i j)
  apply ((hφ.sends (core j)).grad l).eq
    ((hφ.sends (.inr (l,.inl j))).mul (Send.polynomial hs (L.num l (.inl j))))
  rw [←(hL l (.inl j)).2,←mul_assoc,mul_comm _ (applyAt _ _),hL.inv,one_mul]
  rfl

def starts (T : Aux K → germs o) : K → ℝ := fun j => evaluate o (T (core j))
def controls (l : Fin 3) (T : Aux K → germs o) : Bool → germs 0 :=
  fun b => restriction o l (T (control K b))

lemma Tracks.lift (h : Tracks L l T) :
    Lift L l (starts T) (controls l T) (restriction o l ∘ T) := by
  refine ⟨fun _ => Ray.restrict_univariate _ _,fun _ => restrict_value _ _,fun _ => rfl,
    fun b => ?_,fun i j => ?_,fun j => ?_⟩
  · change restriction o l (T (speed K b)) = Line.grad (restriction o l (T (control K b))) l
    rw [h.moves,restrict_axis]
  · have he := congrArg (restriction o l) (h.inverse i j)
    rw [map_mul,map_applyAt,map_one] at he
    exact he
  have he := congrArg (restriction o l) (h.deriv j)
  rw [map_mul,map_applyAt,←restrict_axis] at he
  exact he

end Drive

end Heat.Helmholtz.Rational
