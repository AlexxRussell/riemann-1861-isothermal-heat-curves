module

public import Heat.Helmholtz.ReducedLocal

@[expose] public section

/-! Equality of reduced marks implies equality of all 87 initial entries, even across different finite tests. -/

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

lemma equal_value {f : Batch p} (h : Known (readAt p) s f)
    {x y : Ω} (he : ∀ j, readAt p x (s j) = readAt p y (s j)) :
    readAt p x f = readAt p y f := by
  obtain ⟨D,N,hd,hn⟩ := h
  have hp (q : Poly I) : readAt p x (applyAt s q) = readAt p y (applyAt s q) := by
    rw [map_applyAt,map_applyAt,show readAt p x ∘ s = readAt p y ∘ s from funext he]
  apply mul_left_cancel₀ (hd x)
  rw [←map_mul,hn,hp N,hp D,←map_mul,hn]

variable {k : ChartType} {b : Kind}
abbrev Flagged (k : ChartType) (b : Kind) := {R : Record k // Flag R.entries b}

def family (k b) := gather (k:=k) (Subtype.val : Flagged k b → Record k)

lemma flags (k b) : Flag (state (family k b)) b := by
  have h (i) (h₀ : ∀ x : Flagged k b, modeAt x.val.entries i = 0) :
      modeAt (state (family k b)) i = 0 := by
    funext x
    exact (gather_at Subtype.val x _).trans (h₀ x)
  cases b with
  | zero => exact ⟨h 0 (fun x => x.property.1),h 1 (fun x => x.property.2.1),
      h 2 (fun x => x.property.2.2)⟩
  | fixed => exact ⟨h 1 (fun x => x.property.1),h 2 (fun x => x.property.2)⟩
  | left => exact h 2 (fun x => x.property)
  | right => exact h 1 (fun x => x.property)

lemma marked (x : Flagged k b) (j : Index) :
    readAt (fun w : Flagged k b => w.val.point) x (state (family k b) j) = values x.val j :=
  congrArg (evaluate x.val.point) (gather_at Subtype.val x j)

lemma compare {R S : Record k} (hr : Flag R.entries b) (hs : Flag S.entries b)
    (he : values R ∘ keep b = values S ∘ keep b) : values R = values S := by
  let x : Flagged k b := ⟨R,hr⟩
  let y : Flagged k b := ⟨S,hs⟩
  funext j
  refine (marked x j).symm.trans ((equal_value (all_known (flags k b) j) ?_).trans (marked y j))
  exact fun i => (marked x _).trans ((congrFun he i).trans (marked y _).symm)

end Reduced

end Heat.Helmholtz.Rational
