module

public import Heat.Helmholtz.FibreBlocked

@[expose] public section

/-! Pointwise readings of every marked and promoted coordinate. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

open MvPolynomial (pderiv)
variable [Fintype J] {v : J → ℝ} {i : Fin 3} {α : Bool → ℝ}

open Conic (Direction Isotropic)
open Ray (Readout Picks Resolves Source Seen Sense unknown controls)
variable {q V : Direction} {R : Readout} {z : ℂ} {D : Source p}

open Ray (readVec LabelsAt Pattern Extended prefixState extension jet_iterate)
open Heat.Helmholtz.Invertible (Valid)
variable {S : ∀ x, Invertible.Sheet (readVec D.modes x)}
  {t : Pattern} {M : ∀ x, LabelsAt (S x) t}

open Ray (PairSeed pairSource pairState pairControls naming)
variable {e : Test (Extended t)}

lemma iterate_value (x : Ω) (f : Batch p) (i : Fin 3) (n : ℕ) :
    ((d i)^[n] f) x = (Null.diff (axis i))^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (Null.diff (axis i)) ih

lemma cart_value (x : Ω) (f : Batch p) (i j k : ℕ) :
    Ray.cart f i j k x = Ray.atCart (f x) i j k := by
  rw [Ray.cart,Ray.atCart,iterate_value,iterate_value,iterate_value]

lemma state_value (x : Ω) (D : Source p) (n : ℕ) :
    pointAt p x ∘ Ray.state D n =
      Ray.entries n (fun i => D.rates i x) (readVec D.modes x) := by
  funext j
  rcases j with i|⟨k,i,j⟩
  · rfl
  rw [Function.comp_apply,Ray.entries,Ray.state,Ray.grid]
  split <;> exact cart_value _ _ _ _ _

def read (r : PairSeed t R) : Index (Extended t) → germs r.seed.center :=
  pointAt (fun y : PairSeed t R => y.seed.center) r ∘
    tower (pairState t R) (pairControls t R) R.along

lemma read_entry (r : PairSeed t R) (j : Ray.Coordinate 12) :
    read r (.inr (.inl j)) = Ray.entries 12 r.seed.μ r.seed.wave j :=
  congrFun (state_value r (pairSource t R) 12) j

lemma read_control (r : PairSeed t R) (b : Bool) (j : ℕ) :
    read r (.inl (b,j)) = (Null.diff (axis R.along))^[12+j]
      (Null.diff (axis (if b then R.side else R.along)) (r.seed.wave R.mode)) := by
  change data R.along (controls R (pairSource t R) 12) (b,j) r = _
  rw [shifted_controls,controls,iterate_value]
  rfl

end Fibre

end Heat.Helmholtz.Rational
