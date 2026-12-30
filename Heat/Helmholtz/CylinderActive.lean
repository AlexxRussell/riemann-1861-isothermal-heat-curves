module

public import Heat.Helmholtz.CylinderIff

@[expose] public section

/-! The scalar construction automatically activates all three pairs on any nonempty open patch. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {B U : Set Point} {a b c r : Scalar} {G : ℝ → ℝ} {x : Point} {μ ν σ k d : ℝ}

lemma changed (h : Data s r G x) (hr : regular r (s.mode G r) x)
    (t : ℝ) : ¬ ∀ᶠ y in 𝓝 x, deriv G (r y) = t := by
  intro hs
  have he : deriv G ∘ r =ᶠ[𝓝 x] fun _ => t := hs
  have hg : gradient (deriv G ∘ r) x = 0 := by
    rw [grad_congr he]
    funext i
    simp [gradient,coordinate]
  rw [Weighted.grad_scalar h.label.differentiableAt h.profile.deriv.differentiableAt,
    smul_eq_zero,or_iff_right h.ordinary.1] at hg
  exact hr (by rw [hg,map_zero,LinearMap.zero_apply])

lemma Data.tangent (h : Data s r G x) :
    gradient (s.right G r) x = deriv G (r x) • gradient r x + s.d • gradient (s.mode G r) x := by
  rw [Spec.right,shear_grad (h.profile.comp h.label) h.mode,
    Weighted.grad_scalar h.label.differentiableAt h.profile.differentiableAt]

theorem active (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, Data s r G x ∧ regular r (s.mode G r) x) :
    IndependentPairs U (s.left G r) (s.mode G r) (s.right G r) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hd,hr⟩ := h x hx
  refine ⟨⟨x,hx,(regular_shear hd.label hd.mode (-s.k)).mpr hr⟩,?_,?_⟩
  · apply active_swap
    by_contra hn
    apply changed hd hr 0
    filter_upwards [ho.eventually_mem hx] with y hy
    have he : ¬ regular (s.right G r) (s.mode G r) y := fun he => hn ⟨y,hy,he⟩
    rw [regular,not_ne_iff,(h y hy).1.tangent] at he
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      cross_self,smul_zero,add_zero,smul_eq_zero,or_iff_left (h y hy).2] at he
    exact he
  apply active_swap
  by_contra hn
  have aux (y) (hy : y ∈ U) : s.d + s.k * deriv G (r y) = 0 := by
    have he : ¬ regular (s.left G r) (s.right G r) y := fun he => hn ⟨y,hy,he⟩
    rw [regular,not_ne_iff,(h y hy).1.tangent,Spec.left,
      shear_grad (h y hy).1.label (h y hy).1.mode] at he
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,
      smul_zero,zero_add,add_zero,smul_smul] at he
    rw [←cross_anticomm (gradient r y) (gradient (s.mode G r) y),
      smul_neg,← neg_smul,←add_smul,smul_eq_zero,or_iff_left (h y hy).2] at he
    linear_combination he
  by_cases hk : s.k = 0
  · have he : s.d = 0 := by simpa [hk] using aux x hx
    exact hd.ordinary.2 (by simp [Spec.Q,Spec.δ,Spec.η,hk,he])
  apply changed hd hr (-s.d/s.k)
  filter_upwards [ho.eventually_mem hx] with y hy
  rw [eq_div_iff hk]
  linear_combination aux y hy

end Heat.Helmholtz.Cylinder
