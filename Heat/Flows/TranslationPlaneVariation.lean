module

public import Heat.Flows.TranslationPlaneChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (Frac germ germ_zero germ_eq)
open Moving.Spatial (space)
variable {B U : Set Point} {r s f g : Scalar} {o x : Point} {I : Set ℝ} {u : ℝ → Scalar}

namespace Adapted
variable (h : Adapted B r s)
include h

lemma transverse (hx : o ∈ B) :
    Null.T (germ (h.first _ hx)) (germ (h.second _ hx))
      (Null.G (germ (h.second _ hx)) (germ (h.second _ hx))) ≠ 0 := by
  rw [Null.dot_germ,Null.tangent_germ,Ne,germ_zero]
  intro he
  obtain ⟨U,ho,_,hu,hb⟩ := neighborhood_ball
    ((show ∀ᶠ y in 𝓝 o, y ∈ B from h.dom.mem_nhds hx).and he)
  have hU : U ⊆ B := fun _ hz => (hb _ hz).1
  have H : RegularArc r s U o :=
    ⟨ho,hu,h.first.mono hU,h.second.mono hU,fun _ hz => h.regular _ (hU (on_arc hz).1)⟩
  obtain ⟨y,hy,hn⟩ := h.different hU ho hu
  exact hn (H.constant (fun _ hz => Moving.Spatial.speed_analytic (h.second _ (hU (on_arc hz).1)))
    (fun _ hz => (hb _ (on_arc hz).1).2) y hy)

lemma mixed (hx : o ∈ B) :
    Null.T (germ (h.first _ hx)) (germ (h.second _ hx))
      (Null.G (germ (h.first _ hx)) (germ (h.second _ hx))) = 0 := by
  rw [Null.dot_germ]
  exact constant (f := fun y => gradient r y ⬝ᵥ gradient s y) h.dom hx h.first h.second
    ⟨fun y hy => anaDot (anaGrad (h.first y hy)) (anaGrad (h.second y hy)),arcs_iff.mpr h.mix⟩

lemma lap (hx : o ∈ B) :
    Null.T (germ (h.first _ hx)) (germ (h.second _ hx))
      (Null.lap (germ (h.first _ hx))) = 0 := by
  rw [lap_germ]
  exact constant (f := laplacian r) h.dom hx h.first h.second
    ⟨fun y hy => Fiber.anaLap (h.first y hy),arcs_iff.mpr h.drift⟩

end Adapted
end Spatial

end TranslationODE
end Heat.Flows
