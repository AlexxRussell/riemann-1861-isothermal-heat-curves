module

public import Heat.Helmholtz.ReducedPivot

@[expose] public section

/-! All 87 entries are rational in the selected 83, 84 or 85 entries for the indicated profile. -/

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

variable {H : Family p} {b : Kind}

def entries (H : Family p) (b : Kind) := state H ∘ keep b

lemma spatial (H : Family p) (b : Kind) (c : Bool) : Jet (entries H b) 2 (component H c) := by
  have coord (q : Position) : Known (readAt p) (entries H b) (position (component H c) q) :=
    Known.coord (s:=entries H b) (.inr (.inl (c,q)))
  refine ⟨coord (.inl ()),fun i => ⟨coord (.inr (.inl i)),fun j => ?_⟩⟩
  rcases le_total j i with e|e
  · exact coord (.inr (.inr ⟨(j,i),e⟩))
  rw [d_comm]
  exact coord (.inr (.inr ⟨(i,j),e⟩))

lemma modes (hf : Flag (state H) b) :
    Known (readAt p) (entries H b) (H.F 0 0) ∧
    Known (readAt p) (entries H b) (H.F 1 0) ∧
    Known (readAt p) (entries H b) (H.F 0 1) ∧
    (H.F 1 0 = 0 ∨ H.F 0 1 = 0) := by
  have coord (i : Fin (extra b)) : Known (readAt p) (entries H b) (mode H (select b i)) :=
    Known.coord (s:=entries H b) (.inr (.inr (.inr i)))
  have zero {f : Batch p} (h : f = 0) : Known (readAt p) (entries H b) f :=
    h.symm ▸ Known.zero
  cases b with
  | zero => exact ⟨zero hf.1,zero hf.2.1,zero hf.2.2,.inl hf.2.1⟩
  | fixed => exact ⟨coord ⟨0,by decide⟩,zero hf.1,zero hf.2,.inl hf.1⟩
  | left => exact ⟨coord ⟨0,by decide⟩,coord ⟨1,by decide⟩,zero hf,.inr hf⟩
  | right => exact ⟨coord ⟨0,by decide⟩,zero hf,coord ⟨1,by decide⟩,.inl hf⟩

lemma all_known (hf : Flag (state H) b) (j : Index) :
    Known (readAt p) (entries H b) (state H j) := by
  rcases j with i|z|w|i
  · exact Known.coord (s:=entries H b) (.inl i)
  · exact Known.coord (s:=entries H b) (.inr (.inl z))
  · exact Known.coord (s:=entries H b) (.inr (.inr (.inl w)))
  obtain ⟨h,hl,hr,hz⟩ := modes hf
  fin_cases i
  · exact h
  · exact hl
  · exact hr
  have hσ : Known (readAt p) (entries H b) (const p H.σ) := Known.coord (s:=entries H b) (.inl 2)
  obtain ⟨hu,hv⟩ := recover (spatial H b false) (spatial H b true) hσ h hl hr hz
  have row (i : Fin 4) : Known (readAt p) (entries H b) (tables H i 0 0) :=
    Known.coord (s:=entries H b) (.inr (.inr (.inl (i,⟨(0,0),by decide⟩))))
  exact ((Known.two.mul (row 1)).mul hu).sub ((row 0).mul hv)

end Reduced

end Heat.Helmholtz.Rational
