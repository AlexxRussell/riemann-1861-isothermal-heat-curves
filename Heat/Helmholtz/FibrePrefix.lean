module

public import Heat.Helmholtz.FibreAmplitude

@[expose] public section

/-! In a promoted state, every coordinate below the last two already has all first spatial derivatives. -/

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

lemma shifted_controls (R : Readout) (D : Source p) (n : ℕ) (b : Bool) :
    data R.along (controls R D 12) (b,n) = controls R D (12+n) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [data_succ,ih,Nat.add_succ,Ray.controls_succ]

lemma prefix_eq (M : ∀ x, LabelsAt (S x) t) (R : Readout) (m : ℕ) :
    start m (tower (extension M) (controls R D 12) R.along) = prefixState M R (m+1) := by
  funext j
  rcases j with j|⟨j,b⟩
  · rfl
  exact shifted_controls R D j.val b

lemma coordinate_step (hs : ∀ x, Valid (S x)) (hr : ∀ x, Resolves R (readVec D.modes x))
    (j : Extended t) : Jet (prefixState M R (m+1)) 1 (extension M j) := by
  apply Ray.keep_jet _ ((Ray.finite_rule M hs hr).state j)
  rintro (i|b)
  · exact Known.coord (s:=prefixState M R (m+1)) (.inl i)
  exact Known.coord (s:=prefixState M R (m+1)) (.inr (⟨0,Nat.zero_lt_succ _⟩,b))

lemma control_step (h : Seen s n D) {k : ℕ} (hk : 1+k+1 ≤ n) (R : Readout) (b : Bool) :
    Jet s 1 (controls R D k b) :=
  jet_iterate (i:=R.along) k (((h R.mode).1.le hk).lower (if b then R.side else R.along))

lemma lower (M : ∀ x, LabelsAt (S x) t)
    (hs : ∀ x, Valid (S x)) (hr : ∀ x, Resolves R (readVec D.modes x)) (m : ℕ)
    (j : Prefix (Extended t) m) (hj : ∀ b, j ≠ tip m b) :
    Jet (prefixState M R (m+1)) 1 (prefixState M R (m+1) j) := by
  rcases j with j|⟨j,b⟩
  · exact coordinate_step hs hr j
  have hn : j ≠ Fin.last m := fun he => hj b (by rw [he];rfl)
  have hk : j.val ≠ m := fun he => hn (Fin.ext he)
  exact control_step (Ray.line_rule M hs hr (m+1)) (k:=12+j.val) (by omega) R b

end Fibre

end Heat.Helmholtz.Rational
