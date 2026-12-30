module

public import Heat.Helmholtz.FibrePoint

@[expose] public section

/-! A regular specialization of one polynomial test defines a uniformly rationally closed marked family. -/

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

def regular (r : PairSeed t R) (e : Test (Extended t)) :=
  applyAt (start e.order (read r)) e.poly = 0 ∧
    evaluate r.seed.center (applyAt (start e.order (read r)) e.slope) ≠ 0

abbrev Special (e : Test (Extended t)) (R : Readout) :=
  {r : PairSeed t R // regular r e}

def source (e : Test (Extended t)) (R : Readout) :=
  Ray.collect (fun x : Special e R => x.val.seed)

def names (e : Test (Extended t)) (R : Readout) :
    ∀ x : Special e R, LabelsAt (H:=readVec (source e R).modes x) x.val.sheet t :=
  fun x => x.val.labels

def stage (e : Test (Extended t)) (R : Readout) :=
  prefixState (D:=source e R) (S:=fun x => x.val.sheet) (names e R) R (e.order+1)

lemma stage_read (x : Special e R) :
    pointAt (fun y : Special e R => y.val.seed.center) x ∘ stage e R =
      start e.order (read x.val) := by
  funext j
  rcases j with (j|⟨i,b⟩)|⟨i,b⟩
  · exact (congrFun (state_value x (source e R) 12) j).trans (read_entry x.val j).symm
  · cases b <;> rfl
  change controls R (source e R) (12+i.val) b x = read x.val (.inl (b,i.val))
  rw [read_control,controls,iterate_value]
  rfl

lemma stage_blocks (e : Test (Extended t)) (R : Readout) :
    Blocks (stage e R) e.poly e.side := by
  constructor
  · funext x
    have ht := x.property.1
    rw [←stage_read x,←map_applyAt] at ht
    exact ht
  intro x
  have ht := x.property.2
  rw [←stage_read x,←map_applyAt] at ht
  exact ht

theorem stage_closed (e : Test (Extended t)) (R : Readout) : Ray.Closed (stage e R) :=
  rigid (D:=source e R) (S:=fun x => x.val.sheet) (names e R)
    (fun x => x.val.valid) (fun x => x.val.axis) (stage_blocks e R)

end Fibre

end Heat.Helmholtz.Rational
