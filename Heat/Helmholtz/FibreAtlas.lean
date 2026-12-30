module

public import Heat.Helmholtz.FibreInput

@[expose] public section

/-! Every marked regular seed is covered by a two-input construction or one of finitely many closed realizations. -/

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

def Clean (Z : Finset (Test (Extended t))) (r : PairSeed t R) :=
  ∀ e ∈ Z, evaluate r.seed.center (applyAt (start e.order (read r)) e.slope) = 0 →
    applyAt (start e.order (read r)) e.slope = 0

def Available (Z : Finset (Test (Extended t))) (r : PairSeed t R) :=
  Free (pairState t R) (pairControls t R) R.along (sample (pairState t R) r) ∨
    ∃ e ∈ Z, regular r e

def Atlas (t : Pattern) (R : Readout) (F : Finset (Poly (Extended t)))
    (Z : Finset (Test (Extended t))) :=
  Criterion (pairState t R) (pairControls t R) R.along F ∧
  (∃ L, ∃ h : Records L (pairState t R) (pairControls t R) R.along,
    Two h (Ray.pairTest t) (detailed t R) ∧
    ∀ r, ∃ c, Drive.Ready L R.along (sample (pairState t R) r) c) ∧
  (∀ e ∈ Z, Ray.Checked (stage e R) (detect e) (rebuilt e R)) ∧
  (∀ r : PairSeed t R, Clean Z r → Available Z r)

theorem atlas (t : Pattern) (R : Readout) :
    ∃ F Z, Atlas t R F Z := by
  obtain ⟨F,Z,hF,hZ⟩ := partition (pairState t R) (pairControls t R) R.along
  obtain ⟨L,hL⟩ := (Ray.pair_rule t R).records
  refine ⟨F,Z,hF,⟨L,hL,detailed_two hL,seed_line hL⟩,fun e _ => stage_test e R,fun r hr => ?_⟩
  rcases hZ r with h|⟨e,he,h₁,h₂⟩
  · exact Or.inl h
  exact Or.inr ⟨e,he,h₁,fun h => h₂ (hr e he h)⟩

end Fibre

end Heat.Helmholtz.Rational
