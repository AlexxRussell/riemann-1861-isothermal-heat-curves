module

public import Heat.Helmholtz.InputsAtlas

@[expose] public section

/-! At each chart, only polynomial tests at the initial state and open initial guards restrict the analytic inputs. -/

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
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

namespace Chart
open Ray (DataRing sectionAt inclusion)
variable {C : Chart a l n}

abbrev Map (C : Chart a l n) (o : Point) :=
  DataRing l (auxiliary C.rule C.s l C.b) →+* germs o

def Accepts (C : Chart a l n) (y : C.State → ℝ) (c : Fin C.count → germs 0) :=
  (∀ q ∈ C.tests, applyAt y q = 0) ∧ Ready C.rule l y c

def Solves (C : Chart a l n) (y : C.State → ℝ) (c : Fin C.count → germs 0)
    (φ : C.Map o) :=
  (∀ q ∈ C.tests, applyAt y q = 0) ∧ Spatial C.records y c φ

def output (C : Chart a l n) (φ : C.Map o) (j : K) :=
  sectionAt φ (core (C.old j))

theorem unique (C : Chart a l n) (o : Point) (y : C.State → ℝ) (c : Fin C.count → germs 0) :
    C.Accepts y c ↔ ∃! φ : C.Map o, C.Solves y c φ := by
  constructor
  · rintro ⟨hy,hc⟩
    obtain ⟨φ,hφ,h⟩ := (realize C.records ((C.criterion.2 y).mpr hy) o).mp hc
    exact ⟨φ,⟨hy,hφ⟩,fun ψ hψ => h ψ hψ.2⟩
  rintro ⟨φ,hφ,_⟩
  exact ⟨hφ.1,hφ.2.lift.ready⟩

lemma Solves.sends {y : C.State → ℝ} {c : Fin C.count → germs 0}
    {φ : C.Map o} (h : C.Solves y c φ) (j : K) :
    Send h.2.2.2.transfer (pull p C.source (a j)) (C.output φ j) := by
  rw [←C.same]
  exact h.2.2.2.sends (core _)

lemma recover (hx : C.Covers x) :
    ∃ y c, ∃ φ : C.Map (p x), C.Solves y c φ ∧ C.output φ = fun j => a j x := by
  obtain ⟨z,rfl,hz⟩ := hx
  let φ := inclusion l (auxiliary C.rule C.s l C.b) z
  refine ⟨_,_,φ,⟨(C.criterion.2 _).mp hz,original C.records z⟩,?_⟩
  funext j
  exact congrFun (C.same j) z

end Chart

end Parametric

end Heat.Helmholtz.Rational
