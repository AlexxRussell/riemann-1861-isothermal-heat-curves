module

public import Heat.Flows.SplitMixedIff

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


lemma L_congr {v w : ℝ → ℝ} (he : w =ᶠ[𝓝 r] v) :
    L a c w r = L a c v r := by
  rw [L,L,he.deriv_eq,he.deriv.deriv_eq]

/-- The two real heats differ from any other splitting by one constant
and its negative, constant in space and in time. -/
theorem mixed_unique {W' V' : ℝ → ℝ → ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hi : IsOpen I)
    (hj : IsPreconnected I) (hs : s ∈ I) (hr : r ∈ proj 0 U)
    (hw : HeatOn (proj 0 U) I a c W) (hw' : HeatOn (proj 0 U) I a c W')
    (he : ∀ t ∈ I, EqOn (mixed W V t) (mixed W' V' t) U) :
    ∀ t ∈ I, (∀ x ∈ proj 0 U, W t x - W' t x = W s r - W' s r) ∧
      ∀ y ∈ proj 1 U, V' t y - V t y = W s r - W' s r := by
  have h (t) (ht : t ∈ I) := two_constants (a := fun x => W t x - W' t x)
    (b := fun y => V' t y - V t y) ho hc (by
      intro z hz
      have hh := he t ht hz
      unfold mixed at hh
      linarith) hr
  have hd (t) (ht : t ∈ I) :
      HasDerivAt (fun τ => W τ r-W' τ r) 0 t := by
    have hg : W t =ᶠ[𝓝 r] fun x => W' t x + (W t r - W' t r) := by
      filter_upwards [(proj_open 0 ho).mem_nhds hr] with x hx
      exact sub_eq_iff_eq_add'.mp ((h t ht).1 _ hx)
    apply ((hw.has_time ht hr).sub (hw'.has_time ht hr)).congr_deriv
    rw [L_congr hg,plus_constant _ _ _ (hw'.good.spatial _ ht _ hr),sub_self]
  intro t ht
  rw [←constant_on_interval hi hj hd t ht s hs]
  exact h t ht

end Split
end Heat.Flows
