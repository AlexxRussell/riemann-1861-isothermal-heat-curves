module

public import Heat.Helmholtz.InputsKnown

@[expose] public section

/-! A free state realizes every convergent univariate input after testing the initial denominators. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

variable {L : Rule K n} {b : Fin n → K} {y : K → ℝ}
  {c : Fin n → germs 0} {Y Z : Aux K n → germs 0}

open Ray (Quasi DataRing Extends restrictMap readings sectionAt restriction restrict_axis
  restrict_value data data_succ)
variable {T : Aux K n → germs o}
  {φ ψ : DataRing l (auxiliary L a l b) →+* germs o}
  {w : Aux K n × ℕ → ℝ} {hL : Records L a l b}

open Fibre (base old trial extra join origin_old origin_extra)
open Ray (keep_known)

def Spatial (hL : Records L a l b) (y : K → ℝ) (c : Fin n → germs 0)
    (φ : DataRing l (auxiliary L a l b) →+* germs o) :=
  starts (sectionAt φ) = y ∧ signals l (sectionAt φ) = c ∧
    Extends hL.quasi (readings l (restrictMap φ)) φ

lemma Spatial.lift (hφ : Spatial hL y c φ) : Lift L l y c (restrictMap φ) := by
  rw [←hφ.1,←hφ.2.1]
  exact (tracks (hL:=hL) hφ.2.2).lift

lemma Spatial.unique (hφ : Spatial hL y c φ) (hψ : Spatial hL y c ψ) : φ = ψ := by
  have he := hφ.lift.unique hψ.lift
  have ht := hφ.2.2
  rw [he] at ht
  exact ht.unique hψ.2.2

def Free (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (y : K → ℝ) :=
  ∀ w, Compatible (tower a l b) (Sum.elim w y)

theorem realize [Fintype K] (hL : Records L a l b) (hy : Free a l b y) (o : Point) :
    Ready L l y c ↔
      ∃! φ : DataRing l (auxiliary L a l b) →+* germs o, Spatial hL y c φ := by
  constructor
  · intro hr
    obtain ⟨Y,hY,_⟩ := unique_line.mp hr
    have hc := consistent hL hY (hy _)
    obtain ⟨φ,hφ,_⟩ := (hL.quasi.realize o).mp hc
    have he : restrictMap φ = Y :=
      Ray.univariate_equal (fun _ => Ray.restrict_univariate _ _) hY.line hφ.readings_eq
    subst Y
    have hs : Spatial hL y c φ :=
      ⟨funext fun j => (restrict_value l (sectionAt φ (core j))).symm.trans (hY.start j),
        funext hY.reads,hφ⟩
    exact ⟨φ,hs,fun _ hk => hk.unique hs⟩
  rintro ⟨φ,hφ,_⟩
  exact hφ.lift.ready

lemma original (hL : Records L a l b) (x : Ω) :
    let T := Ray.inclusion l (auxiliary L a l b) x
    Spatial hL (Fibre.sample a x) (signals l (sectionAt T)) T := by
  let φ := Ray.inclusion l (auxiliary L a l b) x
  have hφ := Ray.exact_at hL.quasi x
  refine ⟨rfl,rfl,?_⟩
  rw [hφ.readings_eq]
  exact hφ

end Parametric

end Heat.Helmholtz.Rational
