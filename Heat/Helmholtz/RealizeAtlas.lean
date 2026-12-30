module

public import Heat.Helmholtz.RealizePreserve

@[expose] public section

/-! The four local rational systems each have a finite compatibility test on the original 87 marked coordinates. -/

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

abbrev Layer (k : ChartType) (l : Fin 4) := {R : Record k // Test R.cover.model l}

def records (k : ChartType) (l : Fin 4) : Layer k l → Record k := Subtype.val

def atlas (k : ChartType) (l : Fin 4) := state (gather (records k l))

def values (R : Record k) (j : Index) := evaluate R.point (R.entries j)

lemma atlas_graph (k : ChartType) (l : Fin 4) :
    ∃ L : System87, Graph L (atlas k l) := by
  obtain ⟨G,hG⟩ := uniform_four k
  exact ⟨G l,graph_of (fun x => hG (records k l x) l x.property)⟩

lemma Graph.member (h : Graph L (atlas k l)) (R : Record k) (hr : Test R.cover.model l) :
    Starts L (atlas k l) R.point (values R) := by
  let x : Layer k l := ⟨R,hr⟩
  let φ := (Pi.evalRingHom (fun x : Layer k l => germs (records k l x).point) x).comp
    (algebra (extend L (atlas k l))).subtype
  refine ⟨⟨h.invariant,φ,fun _ _ => rfl⟩,fun j => ?_⟩
  exact congrArg (evaluate R.point) (gather_at (records k l) x j)

theorem local_criterion (k : ChartType) (l : Fin 4) :
    ∃ L : System87, ∃ P : Finset (Poly Ext),
      (∀ R : Record k, Test R.cover.model l → ∀ q ∈ P, applyAt (extend L (values R)) q = 0) ∧
      ∀ o y, (∀ q ∈ P, applyAt (extend L y) q = 0) ↔
        ∃! t : Index → germs o, Solution L o y t ∧ Preserves L (atlas k l) t := by
  obtain ⟨L,h⟩ := atlas_graph k l
  obtain ⟨P,hP⟩ := h.criterion
  refine ⟨L,P,fun R hr => (hP R.point (values R)).mpr ?_,hP⟩
  obtain ⟨t,ht,hp⟩ := h.solution (h.member R hr)
  exact ⟨t,⟨ht,hp⟩,fun _ hh => ht.unique hh.1⟩

end Realize

end Heat.Helmholtz.Rational
