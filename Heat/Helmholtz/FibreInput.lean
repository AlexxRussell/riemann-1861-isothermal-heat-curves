module

public import Heat.Helmholtz.FibreRebuild

@[expose] public section

/-! Both free input traces are actual Cartesian derivatives of the selected spatial mode. -/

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

open Ray (sectionAt enter pairTest pairLocal DataRing)
open Drive (Spatial Ready)

def rawPair {A : Type*} (T : Aux (Extended t) → A) : Ray.Coordinate 12 → A :=
  T ∘ enter ∘ Sum.inl

def detailed (t : Pattern) (R : Readout) : Ray.Result (Aux (Extended t)) :=
  fun o y T => pairLocal t o y T ∧ ∀ b, T (control (Extended t) b) =
    lateral R 0 b (Ray.modes (rawPair T))

variable {L' : Rule (Extended t)}
  {h : Records L' (pairState t R) (pairControls t R) R.along}

lemma trace_exact {w : Aux (Extended t) × ℕ → ℝ}
    {φ : DataRing R.along (auxiliary L' (pairState t R) (pairControls t R) R.along) →+* germs o}
    (hφ : Ray.Extends h.quasi w φ) (b : Bool) :
    sectionAt φ (control (Extended t) b) = lateral R 0 b (Ray.modes (rawPair (sectionAt φ))) := by
  have hr : Ray.Represents hφ.transfer (pairSource t R) 12 (rawPair (sectionAt φ)) :=
    fun j => hφ.sends (enter (.inl j))
  have hh := (hr.mode R.mode).grad (if b then R.side else R.along)
  exact (hφ.sends (control (Extended t) b)).eq (Ray.descend hh R.along 12) rfl

theorem detailed_two (h : Records L' (pairState t R) (pairControls t R) R.along) :
    Two h (pairTest t) (detailed t R) := by
  obtain ⟨q,hq,hg⟩ := pair_two h
  refine ⟨q,hq,fun y hy hn c o => ?_⟩
  constructor
  · intro hc
    obtain ⟨φ,hφ,_⟩ := (hg y hy hn c o).mp hc
    have hh := hφ.2.2
    have ht : Spatial h (pairTest t) (detailed t R) y c φ :=
      ⟨hφ.1,hφ.2.1,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,trace_exact (h:=h) hh.1⟩
    exact ⟨φ,ht,fun _ k => k.unique ht⟩
  rintro ⟨φ,hφ,_⟩
  exact hφ.lift.ready

lemma seed_line (h : Records L a r l) (x : Ω) : ∃ c, Ready L l (sample a x) c := by
  have hh := Drive.tracks (hL:=h) (Ray.exact_at h.quasi x)
  exact ⟨_,hh.lift.ready⟩

end Fibre

end Heat.Helmholtz.Rational
