module

public import Heat.Flows.TranslationPlaneVariation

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

theorem germs (H : Snapshot.System B I r s u) (hi : IsPreconnected I) (hx : o ∈ B) :
    let x := germ (h.first _ hx)
    let z := germ (h.second _ hx)
    let y := germ (h.second _ hx).rexp
    ∃ c : ℝ, c ≠ 0 ∧
      ((∃ d : ℝ, Null.lap x = 0 ∧ Null.lap z = 0 ∧
        Null.G x z = y^2*(Null.C o c*z + Null.C o d)) ∨
        (Null.lap x = -(Null.C o c)*y^2 ∧ Null.lap z = (Null.C o c)^2*y^2 ∧
          Null.G x z = -(Null.C o c)*y^2)) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,hg⟩ := data h.first h.second hx (H.cyclic_mark hi
    (h.varies B Subset.rfl h.dom) hx (h.distinct hx))
  have ha := h.dom.eventually_mem hx
  exact classification (log_germ (h.second _ hx) (ha.mono h.fixed))
    ((axis_germ (h.first _ hx) 2 1 (ha.mono h.translation)).trans (map_one _))
    (speed_germ (h.first _ hx) (h.second _ hx) (ha.mono h.scale))
    (h.mixed hx) (h.lap hx) (h.transverse hx) h₀ h₁ h₂ h₃ hg

end Adapted
end Spatial

end TranslationODE
end Heat.Flows
