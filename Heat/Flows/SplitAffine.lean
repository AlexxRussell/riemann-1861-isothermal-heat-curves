module

public import Heat.Flows.SplitStep

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}


def affine (W V : ℝ → ℝ → ℝ) : Profile := fun t z => W t (z 0) + z 1 * V t (z 0)
def mixed (W V : ℝ → ℝ → ℝ) : Profile := fun t z => W t (z 0) + V t (z 1)

lemma Good.affine (hw : Good (proj 0 U) I W) (hv : Good (proj 0 U) I V) :
    Good U I (Split.affine W V) :=
  (hw.project 0).add ((Good.pick 1).mul (hv.project 0))

lemma Good.mixed (hw : Good (proj 0 U) I W) (hv : Good (proj 1 U) I V) :
    Good U I (Split.mixed W V) :=
  (hw.project 0).add (hv.project 1)

theorem affine_factor (ho : IsOpen U) (hc : IsPreconnected U) (hi : IsOpen I)
    (hf : Good U I F) (hd : ∀ t ∈ I, ∀ x ∈ U, step e₂ (step e₂ (F t)) x = 0) :
    ∃ W V, Good (proj 0 U) I W ∧ Good (proj 0 U) I V ∧
      ∀ t ∈ I, EqOn (F t) (affine W V t) U := by
  have hg : Good U I (fun t => step e₂ (F t)) := hf.direction ho hi e₂
  obtain ⟨V,hV,he⟩ := factor_profile ho hc hi (show (0 : Fin 2) ≠ 1 by decide)
    hg (by rw [second_axis]; exact hd)
  let G := fun t z => F t z - z 1 * V t (z 0)
  have hG : Good U I G := hf.sub ((Good.pick 1).mul (hV.project 0))
  have h₀ : ∀ t ∈ I, ∀ z ∈ U, step (axis 1) (G t) z = 0 := by
    intro t ht z hz
    have hv := hV.spatial t ht _ (mem_proj 0 hz)
    have hr := pick_analytic 1 z
    change AnalyticAt ℝ (fun z : Labels => z 1) z at hr
    unfold G
    rw [second_axis,step_sub (g := fun y : Labels => y 1 * V t (y 0)) _ (hf.spatial _ ht _ hz) (hr.mul (analytic_scalar 0 hv)),
      step_mul _ hr (analytic_scalar 0 hv),step_pure _ _ hv,step_pick,he _ ht _ hz]
    simp [e₂]
  obtain ⟨W,hW,h'⟩ := factor_profile ho hc hi (show (0 : Fin 2) ≠ 1 by decide) hG h₀
  refine ⟨W,V,hW,hV,fun t ht z hz => ?_⟩
  exact sub_eq_iff_eq_add.mp (h' t ht z hz)

end Split
end Heat.Flows
