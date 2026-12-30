module

public import Heat.Helmholtz.DriveTrace

@[expose] public section

/-! A spatial solution can be specified by the point state and the two control traces alone. -/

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

def Spatial (hL : Records L a u l) (test : Ray.Test (Aux K)) (goal : Result (Aux K))
    (y : K → ℝ) (c : Bool → germs 0) (φ : DataRing l (auxiliary L a u l) →+* germs o) :=
  starts (sectionAt φ) = y ∧ controls l (sectionAt φ) = c ∧
    Ray.compatibleMap hL.quasi test goal (restrictMap φ) φ

lemma Spatial.lift (hφ : Spatial hL test goal y c φ) : Lift L l y c (restrictMap φ) := by
  rw [←hφ.1,←hφ.2.1]
  exact (tracks (hL:=hL) hφ.2.2.1).lift

lemma Spatial.unique (hφ : Spatial hL test goal y c φ)
    (hψ : Spatial hL test goal y c ψ) : φ = ψ := by
  have he := hφ.lift.unique hψ.lift
  have ht := hφ.2.2.1
  rw [he] at ht
  exact ht.unique hψ.2.2.1

lemma spatial_of (hY : Lift L l y c Y) (hφ : Ray.compatibleMap hL.quasi test goal Y φ) :
    Spatial hL test goal y c φ := by
  have he := hφ.2.1
  subst Y
  refine ⟨?_,funext hY.reads,hφ⟩
  funext j
  exact (restrict_value l (sectionAt φ (core j))).symm.trans (hY.start j)

def Allows (L : Rule K) (P : Finset (Poly (Aux K × ℕ))) (q : Poly (Aux K × ℕ))
    (l : Fin 3) (y : K → ℝ) (c : Bool → germs 0) :=
  Ready L l y c ∧ ∀ Y, Lift L l y c Y → Ray.LineAllows P q l Y

lemma allows_of {P : Finset (Poly (Aux K × ℕ))} {q : Poly (Aux K × ℕ)}
    (hY : Lift L l y c Y) (h : Ray.LineAllows P q l Y) : Allows L P q l y c :=
  ⟨hY.ready,fun _ hZ => hY.unique hZ ▸ h⟩

end Drive

end Heat.Helmholtz.Rational
