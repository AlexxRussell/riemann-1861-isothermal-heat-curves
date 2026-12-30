module

public import Heat.Helmholtz.FibreTrial

@[expose] public section

/-! Two unrestricted analytic inputs give actual ordinary Helmholtz germs on the marked single-pair branch. -/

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

open Ray (Test Result sectionAt DataRing Extends restrictMap Carries)
open Realize (Send)
variable {test : Ray.Test (Aux K)} {goal : Ray.Result (Aux K)} {hL : Records L a r l}
  {φ : DataRing l (auxiliary L a r l) →+* germs o}

open Ray (Readout Pattern PairSeed Extended enter pairState pairSource pairControls pairTest pairLocal)
variable {t : Pattern} {R : Readout}

def Two (hL : Records L a r l) (test : Ray.Test (Aux K)) (goal : Ray.Result (Aux K)) :=
  ∃ q : Poly K, Good (readAt p) (applyAt a q) ∧
    ∀ y, Free a r l y → applyAt y q ≠ 0 → ∀ c o, Drive.Ready L l y c ↔
      ∃! φ : DataRing l (auxiliary L a r l) →+* germs o, Drive.Spatial hL test goal y c φ

theorem pair_two {L : Rule (Extended t)}
    (h : Records L (pairState t R) (pairControls t R) R.along) :
    Two h (pairTest t) (pairLocal t) := by
  have hf : Known (readAt (fun y : PairSeed t R => y.seed.center)) (pairState t R)
      (Ray.gateAt (pairSource t R)) := detector_known
    (Ray.extension_seen (D:=pairSource t R) (S:=fun y => y.sheet) (Ray.naming t R))
  have ht : Carries (auxiliary L (pairState t R) (pairControls t R) R.along)
      (Ray.gateAt (pairSource t R)) (pairTest t) := by
    intro I s o φ T hh
    exact Ray.gate_carries (pairSource t R) 12 (φ:=φ) (t:=T ∘ enter ∘ Sum.inl)
      (fun j => hh (enter (.inl j)))
  obtain ⟨q,hq,hg⟩ := guard h hf (fun y => y.seed.good) ht
  refine ⟨q,hq,fun y hy hn c o => trial_lift hg ?_ hy hn o⟩
  intro o φ w hφ he
  have hr : Ray.Represents hφ.transfer (pairSource t R) 12 (sectionAt φ ∘ enter ∘ Sum.inl) :=
    fun j => hφ.sends (enter (.inl j))
  exact hr.local_modes (y:=Ray.zeroTable w ∘ enter ∘ Sum.inl)
    (fun j => hφ.initial (enter (.inl j))) he

end Fibre

end Heat.Helmholtz.Rational
