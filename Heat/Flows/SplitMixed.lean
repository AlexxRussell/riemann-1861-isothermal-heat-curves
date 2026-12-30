module

public import Heat.Flows.SplitIncrement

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

variable {a b : ℝ → ℝ} {c d k s : ℝ}


theorem mixed_factor (ho : IsOpen U) (hc : IsConnected U) (hi : IsOpen I)
    (hf : Good U I F) (hd : ∀ t ∈ I, ∀ x ∈ U, step e₁ (step e₂ (F t)) x = 0) :
    ∃ W V, Good (proj 0 U) I W ∧ Good (proj 1 U) I V ∧
      ∀ t ∈ I, EqOn (F t) (mixed W V t) U := by
  obtain ⟨s,hs⟩ := (proj_connected 0 hc).nonempty
  obtain ⟨W,hw,he⟩ := horizontal ho hc.isPreconnected hi hf hs hd
  let G := fun t z => F t z - W t (z 0)
  have hG : Good U I G := hf.sub (hw.project 0)
  have h₀ : ∀ t ∈ I, ∀ z ∈ U, step (axis 0) (G t) z = 0 := by
    intro t ht z hz
    have ha := hw.spatial t ht _ (mem_proj 0 hz)
    unfold G
    rw [first_axis,step_sub _ (hf.spatial _ ht _ hz) (analytic_scalar 0 ha),step_pure _ _ ha,
      he _ ht _ hz]
    simp [e₁]
  obtain ⟨V,hv,h'⟩ := factor_profile ho hc.isPreconnected hi (show (1 : Fin 2) ≠ 0 by decide) hG h₀
  refine ⟨W,V,hw,hv,fun t ht z hz => ?_⟩
  exact sub_eq_iff_eq_add'.mp (h' t ht z hz)

theorem two_constants (ho : IsOpen U) (hc : IsPreconnected U)
    (he : ∀ z ∈ U, a (z 0) = b (z 1)) (hr : r ∈ proj 0 U) :
    (∀ x ∈ proj 0 U, a x = a r) ∧ ∀ y ∈ proj 1 U, b y = a r := by
  have h (x) (hx : x ∈ U) (y) (hy : y ∈ U) : a (x 0) = a (y 0) := by
    refine hc.induction₂ (fun x y => a (x 0) = a (y 0)) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun _ _ _ _ h => h.symm) hx hy
    intro z hz
    have hm : Function.update z 0 (z 0) ∈ U := by simpa using hz
    have hn := (continuous_apply 0).continuousAt.eventually
      ((update_analytic z 0 (z 0)).continuousAt.eventually (ho.eventually_mem hm))
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hn] with u hu
    exact (he _ hz).trans (by simpa using (he _ hu).symm)
  obtain ⟨x,hx,rfl⟩ := hr
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    exact h y hy x hx
  rintro _ ⟨y,hy,rfl⟩
  exact (he _ hy).symm.trans (h y hy x hx)

end Split
end Heat.Flows
