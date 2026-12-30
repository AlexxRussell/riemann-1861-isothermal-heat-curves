module

public import Heat.Helmholtz.MixedWaveSamples

@[expose] public section

/-! The independent-speed branch has at most eight free line inputs. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

open BiWave (Stack stack slot stack_jet stack_lower normal peak)
open Parametric (Extended augmented SpacePlus sensor AvailablePlus)
open Module (finrank)
variable {Ω : Type} {p : Ω → Point} {x : Ω}

variable {D : Bundle p} {v : Extended Slot (Fin 5) → ℝ}

lemma samples_injective (hr : Regular D x) (hg : GoodLine (coefficient D x) t)
    (hy : (BiWave.normal D.R x ⨯₃ BiWave.normal D.B x) ⨯₃ direction t ≠ 0) :
    Function.Injective ((samples (coefficient D x) t).comp (Space D x).subtype) := by
  intro v w he
  have hv := sub_eq_zero.mpr he
  rw [←map_sub] at hv
  obtain ⟨ha,hb,hc⟩ := reads (v:=(v-w).val) (S:=coefficient D x) (t:=t) hv
  have hu := top_zero (v-w).property hr hy ha
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact determined (v-w).property hr hu (((pair (v-w).property hr).law hu).four hg hb hc)

theorem available (hr : Regular D x) : AvailablePlus (state D) (row D 4) 8 x := by
  obtain ⟨j,hg,hy⟩ := four_lines hr.independent (coefficient_symm D x) hr.coefficient
  refine ⟨⟨j,sees hr (by simpa using hg) hy⟩,?_⟩
  have hh : (BiWave.normal D.R x ⨯₃ BiWave.normal D.B x) ⨯₃ direction j.val ≠ 0 := by
    simpa [ray,direction] using hy
  simpa using LinearMap.finrank_le_finrank_of_injective (samples_injective hr hg hh)

theorem menu (D : Bundle p) :
    ∃ L : Parametric.Menu (state D) 8,
      Parametric.Complete (state D) L (Regular D) := by
  obtain ⟨L,hL⟩ := Parametric.menu_plus (state D) (row D 4) 8
  exact ⟨L,hL.weaken fun _ h => available h⟩

end MixedWave

end Heat.Helmholtz.Rational
