module

public import Heat.Helmholtz.FibreGuard

@[expose] public section

/-! If no polynomial condition remains on the control jets, both analytic controls are arbitrary up to open initial guards. -/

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

def Delivers (hL : Records L a r l) (test : Ray.Test (Aux K)) (goal : Ray.Result (Aux K)) :=
  ∀ {o : Point} {φ : DataRing l (auxiliary L a r l) →+* germs o}
    {w : Aux K × ℕ → ℝ}, Extends hL.quasi w φ →
      evaluate o (test o (sectionAt φ)) ≠ 0 → goal o (Ray.zeroTable w) (sectionAt φ)

def Free (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3) (y : K → ℝ) :=
  ∀ w, Compatible (tower a r l) (Sum.elim w y)

theorem trial_lift [Fintype K] {q : Poly K} (h : Admits hL test q)
    (hv : Delivers hL test goal) (hy : Free a r l y) (hq : applyAt y q ≠ 0) (o : Point) :
    Drive.Ready L l y c ↔
    ∃! φ : DataRing l (auxiliary L a r l) →+* germs o, Drive.Spatial hL test goal y c φ := by
  constructor
  · intro hr
    obtain ⟨Y,hY,_⟩ := Drive.unique_line.mp hr
    have hc := consistent hL hY (hy _)
    obtain ⟨φ,hφ,_⟩ := (hL.quasi.realize o).mp hc
    have ht := h hY hφ hq
    have he : restrictMap φ = Y :=
      Ray.univariate_equal (fun _ => Ray.restrict_univariate _ _) hY.line hφ.readings_eq
    have hs := Drive.spatial_of (hL:=hL) (test:=test) (goal:=goal)
      hY ⟨hφ,he,ht,hv hφ ht⟩
    exact ⟨φ,hs,fun _ hk => hk.unique hs⟩
  rintro ⟨φ,hφ,_⟩
  exact hφ.lift.ready

end Fibre

end Heat.Helmholtz.Rational
