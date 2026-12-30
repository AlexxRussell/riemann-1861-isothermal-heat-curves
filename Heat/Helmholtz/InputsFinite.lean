module

public import Heat.Helmholtz.InputsEvaluate

@[expose] public section

/-! The unrestricted locus is defined by a finite list of integer polynomials in the initial state. -/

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

variable {P : Poly (Index K n)} {u : (Fin n × ℕ) → ℤ}

def equations (a : K → Batch p) (l : Fin 3) (b : Fin n → K) : Set (Poly K) :=
  {q | ∃ (P : Poly (Index K n)) (w : (Fin n × ℕ) → ℤ),
    applyAt (tower a l b) P = 0 ∧ q = specialize w P}

def Criterion (a : K → Batch p) (l : Fin 3) (b : Fin n → K)
    (F : Finset (Poly K)) :=
  (↑F : Set (Poly K)) ⊆ equations a l b ∧
    ∀ y, Free a l b y ↔ ∀ q ∈ F, applyAt y q = 0

lemma free_iff : Free a l b y ↔ ∀ q ∈ equations a l b, applyAt y q = 0 := by
  constructor
  · rintro h _ ⟨P,w,hP,rfl⟩
    rw [specialize_eval]
    exact h _ P hP
  exact fun h u P hP => all_values (fun w => h _ ⟨P,w,hP,rfl⟩) u

theorem criterion [Finite K] (a : K → Batch p) (l : Fin 3) (b : Fin n → K) :
    ∃ F, Criterion a l b F := by
  let E := equations a l b
  obtain ⟨F,hF,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=Poly K) E).mp
    (IsNoetherian.noetherian _)
  refine ⟨F,hF,fun y => free_iff.trans ⟨fun h q hq => h q (hF hq),fun h q hq => ?_⟩⟩
  have ht : Submodule.span (Poly K) E ≤ RingHom.ker (applyAt y) := by
    rw [he]
    exact Submodule.span_le.mpr fun f hf => RingHom.mem_ker.mpr (h f hf)
  exact RingHom.mem_ker.mp (ht (Submodule.subset_span hq))

end Parametric

end Heat.Helmholtz.Rational
