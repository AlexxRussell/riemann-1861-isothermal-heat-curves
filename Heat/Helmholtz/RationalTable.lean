module

public import Heat.Helmholtz.RationalIndex

@[expose] public section

/-! The state reads the normalized pair and profile data, independent of the chosen ordinary orientation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

lemma state_spatial (H : Family p) (b : Bool) : Jet (state H) 2 (component H b) := by
  have coord (q : Position) : Known (readAt p) (state H) (position (component H b) q) :=
    Known.coord (s:=state H) (Sum.inr (.inl (b,q)))
  refine ⟨coord (.inl ()),fun i => ⟨coord (.inr (.inl i)),fun j => ?_⟩⟩
  rcases le_total j i with e|e
  · exact coord (.inr (.inr ⟨(j,i),e⟩))
  rw [d_comm]
  exact coord (.inr (.inr ⟨(i,j),e⟩))

lemma state_label (H : Family p) (i : Fin 4) : Prefix (state H) 4 (tables H i) := by
  intro l r e
  let m : Indices := ⟨(⟨l,by omega⟩,⟨r,by omega⟩),e⟩
  exact Known.coord (s:=state H) (Sum.inr (.inr (.inl (i,m))))

lemma state_marked (H : Family p) : Marked (state H) H.X H.F H.σ :=
  ⟨Known.coord (s:=state H) (.inl 2),Known.coord (s:=state H) (.inr (.inr (.inr 0))),
    Known.coord (s:=state H) (.inr (.inr (.inr 1))),Known.coord (s:=state H) (.inr (.inr (.inr 2))),
    Known.coord (s:=state H) (.inr (.inr (.inr 3)))⟩

lemma state_visible (H : Family p) : Visible (state H) 4 H.X := by
  have hμ : Known (readAt p) (state H) (const p H.μ) := Known.coord (s:=state H) (.inl 0)
  have hν : Known (readAt p) (state H) (const p H.ν) := Known.coord (s:=state H) (.inl 1)
  have h₀ : Known (readAt p) (state H) (const p (fun _ => 0)) := Known.zero
  have hΔ : Known (readAt p) (state H) (const p (fun x => H.μ x - H.ν x)) := by
    rw [show const p (fun x => H.μ x - H.ν x) = const p H.μ - const p H.ν by
      funext x;exact map_sub (Null.const (p x)) _ _]
    exact hμ.sub hν
  refine ⟨state_spatial H false,state_spatial H true,?_,?_,?_,?_,
    state_label H 0,state_label H 1,state_label H 2,state_label H 3⟩
  all_goals
    simp only [H.law]
    cases H.k <;> first | exact hμ | exact hν | exact h₀ | exact hΔ

end Heat.Helmholtz.Rational
