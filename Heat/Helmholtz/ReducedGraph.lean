module

public import Heat.Helmholtz.ReducedKnown

@[expose] public section

/-! Each restricted family has a rational differential system in the selected entries, with polynomial tests for compatible initial values. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}

variable {k : ChartType} {b : Kind} {l : Fin 4}

abbrev Layer (k : ChartType) (l : Fin 4) (b : Kind) :=
  {R : Record k // Test R.cover.model l ∧ Flag R.entries b}

def records (k : ChartType) (l : Fin 4) (b : Kind) : Layer k l b → Record k := Subtype.val

def charts (k : ChartType) (l : Fin 4) (b : Kind) := gather (records k l b)

def atlas (k : ChartType) (l : Fin 4) (b : Kind) := entries (charts k l b) b

lemma flag (k l b) : Flag (state (charts k l b)) b := by
  have h (i) (h₀ : ∀ x : Layer k l b, modeAt x.val.entries i = 0) :
      modeAt (state (charts k l b)) i = 0 := by
    funext x
    exact (gather_at (records k l b) x _).trans (h₀ x)
  cases b with
  | zero => exact ⟨h 0 (fun x => x.property.2.1),h 1 (fun x => x.property.2.2.1),
      h 2 (fun x => x.property.2.2.2)⟩
  | fixed => exact ⟨h 1 (fun x => x.property.2.1),h 2 (fun x => x.property.2.2)⟩
  | left => exact h 2 (fun x => x.property.2)
  | right => exact h 1 (fun x => x.property.2)

theorem graph (k l b) :
    ∃ L : SystemN (Slot b), Graph L (atlas k l b) ∧
      ∀ j, state (charts k l b) j ∈ algebra (extend L (atlas k l b)) := by
  obtain ⟨A,h⟩ := uniform_four k
  have hg : Graph (A l) (state (charts k l b)) :=
    graph_of (fun x => h (records k l b x) l x.property.1)
  refine compress (u:=state (charts k l b)) (keep b) ?_ (all_known (flag k l b))
  exact fun i j => ⟨(A l).den i j,(A l).num i j,hg i j⟩

lemma member {L : SystemN (Slot b)} (h : Graph L (atlas k l b)) (R : Record k)
    (hr : Test R.cover.model l) (hf : Flag R.entries b) :
    Starts L (atlas k l b) R.point (values R ∘ keep b) := by
  let x : Layer k l b := ⟨R,hr,hf⟩
  let φ := (Pi.evalRingHom (fun x : Layer k l b => germs (records k l b x).point) x).comp
    (algebra (extend L (atlas k l b))).subtype
  refine ⟨⟨h.invariant,φ,fun _ _ => rfl⟩,fun j => ?_⟩
  exact congrArg (evaluate R.point) (gather_at (records k l b) x (keep b j))

lemma criterion [Fintype K] {L : SystemN K} {u : K → Batch p} (h : Graph L u) :
    ∃ Q : Finset (Poly K), ∀ o y, Starts L u o y ↔
      Domain L y ∧ ∀ q ∈ Q, applyAt y q = 0 := by
  obtain ⟨P,hP⟩ := h.finite
  obtain ⟨Q,hQ⟩ := Realize.clear L P
  refine ⟨Q,fun o y => ⟨fun hy => ?_,fun hy => (hP o y).mpr ((hQ y hy.1).mpr hy.2)⟩⟩
  obtain ⟨t,ht,_⟩ := h.solution hy
  exact ⟨ht.domain,(hQ y ht.domain).mp ((hP o y).mp hy)⟩

end Reduced

end Heat.Helmholtz.Rational
