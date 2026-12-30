module

public import Heat.Helmholtz.InputsObstruction

@[expose] public section

/-! A solution has free initial state, or some simple constraint on a finite prefix. -/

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

open Fibre (sample pointAt)
variable [NeZero n]

lemma from_equation {q : Poly K} (h : q ∈ equations a l b) :
    ∃ Z : Finset (Test K n), ∀ x, applyAt (sample a x) q ≠ 0 →
      ∃ e ∈ Z, Simple (pointAt p x ∘ tower a l b) e := by
  obtain ⟨P,w,hP,rfl⟩ := h
  obtain ⟨N,hN⟩ := limit P
  refine ⟨choices P w N,fun x hq => ?_⟩
  let _ := Ray.char_zero (p x)
  refine choices_cover (P:=P) (w:=w) ?_ (hN _ le_rfl _ w) ?_
  · rw [←map_applyAt,hP,map_zero]
  intro hz
  have hh := congrArg (evaluate (p x)) hz
  rw [map_applyAt,map_zero] at hh
  exact hq hh

theorem partition [Finite K] (a : K → Batch p) (l : Fin 3) (b : Fin n → K) :
    ∃ F : Finset (Poly K), ∃ Z : Finset (Test K n), Criterion a l b F ∧
      ∀ x, Free a l b (sample a x) ∨ ∃ e ∈ Z, Simple (pointAt p x ∘ tower a l b) e := by
  classical
  obtain ⟨F,hF⟩ := criterion a l b
  choose Z hZ using fun q : ↥F => from_equation (hF.1 q.property)
  refine ⟨F,Finset.univ.biUnion Z,hF,fun x => ?_⟩
  by_cases h : Free a l b (sample a x)
  · exact Or.inl h
  rw [hF.2] at h
  push Not at h
  obtain ⟨q,hq,hn⟩ := h
  obtain ⟨e,he,hs⟩ := hZ ⟨q,hq⟩ x hn
  exact Or.inr ⟨e,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,he⟩,hs⟩

end Parametric

end Heat.Helmholtz.Rational
