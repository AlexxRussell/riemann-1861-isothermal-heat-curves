module

public import Heat.Helmholtz.DriveData

@[expose] public section

/-! Finite compatibility equations after solving the driven line system. -/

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


variable {test : Ray.Test (Aux K)} {goal : Result (Aux K)}

def TwoInputs (hL : Records L a u l) (test : Ray.Test (Aux K)) (goal : Result (Aux K)) :=
  (∀ y c, Ready L l y c ↔ ∃! Y, Lift L l y c Y) ∧
  ∃ (P : Finset (Poly (Aux K × ℕ))) (q : Poly (Aux K × ℕ)),
    (∀ x, let T := sectionAt (Ray.inclusion l (auxiliary L a u l) x)
          Allows L P q l (starts T) (controls l T)) ∧
    ∀ (o : Point) y c, Allows L P q l y c ↔
      ∃! φ : DataRing l (auxiliary L a u l) →+* germs o, Spatial hL test goal y c φ

theorem two_inputs [Fintype K] (hf : Ray.FiniteLine hL.quasi test goal) :
    TwoInputs hL test goal := by
  obtain ⟨P,q,hx,h⟩ := hf
  refine ⟨fun _ _ => unique_line,P,q,fun x => ?_,fun o y c => ?_⟩
  · exact allows_of (tracks (hL:=hL) (Ray.exact_at hL.quasi x)).lift (hx x)
  constructor
  · rintro ⟨hr,hh⟩
    obtain ⟨Y,hY,_⟩ := unique_line.mp hr
    obtain ⟨φ,hφ,_⟩ := (h o Y).mp (hh Y hY)
    have hs := spatial_of (hL:=hL) hY hφ
    exact ⟨φ,hs,fun _ ht => ht.unique hs⟩
  rintro ⟨φ,hφ,_⟩
  exact allows_of hφ.lift ((h o (restrictMap φ)).mpr
    ⟨φ,hφ.2.2,fun _ hψ => hψ.1.unique hφ.2.2.1⟩)

end Drive

end Heat.Helmholtz.Rational
