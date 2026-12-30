module

public import Heat.Helmholtz.RealizeDrift

@[expose] public section

/-! Every regular realization yields an ordinary patch, with all seven underlying functions fixed. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

def rows (X : Recovery.Model o) : Fin 4 → Recovery.Rows o := ![X.C,X.D,X.U,X.V]

variable {σ : ℝ}

structure Matches (P : Recovery.Patch M A B C σ o) (t : Index → germs o) : Prop where
  left : P.model.a = base t false
  right : P.model.b = base t true
  label : ∀ i, rows P.model i 0 0 = row t i
  mode : Recovery.table P.ordinary.submersion P.analytic 0 0 = modeAt t 0

lemma Represents.patch (h : Represents φ H t) (hm : Mark t y) (hr : Regular y) :
    ∃ A B C, ∃ P : Recovery.Patch (H.k.law (rate y 0) (rate y 1)) A B C (rate y 2) o,
      Matches P t := by
  obtain ⟨A,hA,ha⟩ := Null.rep (base t false)
  obtain ⟨B,hB,hb⟩ := Null.rep (base t true)
  obtain ⟨hs,_⟩ := rate_submersion h.spatial hm hr hA hB ha hb
  have hD (i) := descend (c:=row t i) hs (by rw [ha,hb];exact h.fixed i)
  choose X hX he using hD
  have hN := h.normalized hm hr hs ha hb hX he
  have hO := h.ordinary hm hN ha hb
  obtain ⟨U,hU,hu⟩ := descend (c:=modeAt t 0) hs (by rw [ha,hb];exact h.flat)
  have hw := h.wave hm
  rw [←hu] at hw
  let P : Recovery.Patch (H.k.law (rate y 0) (rate y 1)) A B (U ∘ Flows.pair A B) (rate y 2) o :=
    ⟨intercept X,direction X,U,hO,hU,EventuallyEq.rfl,
      (hO.equivalence hU).mp (eigen_of (hU.comp hs.pair_ana) hw)⟩
  refine ⟨A,B,_,P,ha,hb,?_,(Recovery.table_at hs hU).trans hu⟩
  intro i
  fin_cases i
  · exact (Recovery.table_at hs (hX 0)).trans (he 0)
  · exact (Recovery.table_at hs (hX 1)).trans (he 1)
  · exact (Recovery.table_at hs (hX 2)).trans (he 2)
  exact (Recovery.table_at hs (hX 3)).trans (he 3)

lemma invert (k : ChartType) (A B : Scalar) :
    ∃ a b : Scalar, k.left a b = A ∧ k.right a b = B := by
  cases k
  · exact ⟨A,B,rfl,rfl⟩
  · exact ⟨B,A,rfl,rfl⟩
  exact ⟨A,B-A,rfl,add_sub_cancel _ _⟩

end Realize

end Heat.Helmholtz.Rational
