module

public import Heat.Flows.RootSolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}

variable {p q ℓ m : ℝ} {α β : ℝ → ℝ}


theorem unique {p' q' : ℝ} {P : Correction} (ho : IsOpen U) (hn : U.Nonempty) (hs : s ∈ I)
    (he : ∀ t ∈ I, EqOn (extension P s d ℓ p q W t) (extension P s d ℓ p' q' V t) U) :
    p = p' ∧ q = q' ∧ ∀ t ∈ I, EqOn (W t) (V t) (proj 0 U) := by
  obtain ⟨z,hz⟩ := hn
  have h : ∀ᶠ y in 𝓝 (z 1), Function.update z 1 y ∈ U :=
    (update_analytic z 1 (z 1)).continuousAt.eventually (ho.eventually_mem (by simpa using hz))
  let A := W s (z 0)+P p q s (z 0)
  let C := V s (z 0)+P p' q' s (z 0)
  have hv : ∀ᶠ y in 𝓝 (z 1), A-C + (p-p')*y + (q-q')*y^2 = 0 := by
    filter_upwards [h] with y hy
    have e := he _ hs hy
    simp only [extension,mixed,curve,sq,linear,sub_self,zero_mul,add_zero,
      Function.update_self,Function.update_of_ne (show (0:Fin 2) ≠ 1 by decide)] at e
    unfold A C
    linear_combination e
  obtain ⟨_,hp,hq⟩ := extract hv
  obtain rfl := sub_eq_zero.mp hp
  obtain rfl := sub_eq_zero.mp hq
  refine ⟨rfl,rfl,?_⟩
  rintro t ht _ ⟨x,hx,rfl⟩
  exact add_right_cancel (add_right_cancel (he t ht hx))

end Root
end Split
end Heat.Flows
