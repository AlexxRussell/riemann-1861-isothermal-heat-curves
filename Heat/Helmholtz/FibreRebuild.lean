module

public import Heat.Helmholtz.FibreSpecial

@[expose] public section

/-! Closed branches also realize all promoted coordinates and preserve the simple polynomial constraint. -/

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

def raw {A : Type*} (U : Prefix (Extended t) m → A) : Ray.Coordinate 12 → A :=
  U ∘ Sum.inl ∘ Sum.inl

def detect (e : Test (Extended t)) : Ray.Test (Prefix (Extended t) e.order) :=
  fun o T => Ray.gate 12 o (raw T) * applyAt T e.slope

def lateral (R : Readout) (n : ℕ) (b : Bool) (U : Fin 3 → germs o) :=
  (Null.diff (axis R.along))^[12+n]
    (Null.diff (axis (if b then R.side else R.along)) (U R.mode))

def rebuilt (e : Test (Extended t)) (R : Readout) : Ray.Result (Prefix (Extended t) e.order) :=
  fun o y T => Ray.Local 12 o (raw y) (raw T) ∧
    (∀ j b, T (.inr (j,b)) = lateral R j.val b (Ray.modes (raw T))) ∧
    applyAt T e.poly = 0 ∧ applyAt y e.slope ≠ 0

theorem stage_test (e : Test (Extended t)) (R : Readout) :
    Ray.Checked (stage e R) (detect e) (rebuilt e R) := by
  have hg : Good (readAt (fun x : Special e R => x.val.seed.center))
      (Ray.gateAt (source e R) * applyAt (stage e R) e.slope) :=
    Good.mul (fun x => x.val.seed.good) (stage_blocks e R).2
  apply Ray.checked (stage_closed e R) _ hg
  · intro I s o y φ T h hm he
    have hr : Ray.Represents φ (source e R) 12 (raw T) := fun j => h (.inl (.inl j))
    rw [detect,map_mul,map_applyAt,show evaluate o ∘ T = y from funext hm] at he
    refine ⟨hr.local_modes (y:=raw y) (fun j => hm (.inl (.inl j))) (left_ne_zero_of_mul he),
      ?_,?_,right_ne_zero_of_mul he⟩
    · intro j b
      have hh := (hr.mode R.mode).grad (if b then R.side else R.along)
      exact (h (.inr (j,b))).eq (Ray.descend hh R.along (12+j.val)) rfl
    exact (Realize.Send.polynomial h e.poly).eq (Realize.Send.zero _) (stage_blocks e R).1
  intro I s o φ T h
  exact (Ray.gate_carries (source e R) 12 (φ:=φ) (t:=raw T)
    (fun j => h (.inl (.inl j)))).mul (Realize.Send.polynomial h e.slope)

end Fibre

end Heat.Helmholtz.Rational
