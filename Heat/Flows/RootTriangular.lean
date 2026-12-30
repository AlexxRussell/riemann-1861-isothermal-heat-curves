module

public import Heat.Flows.RootSeparate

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


def forcing (d k m p q x : ℝ) := d*p+2*q*(k*x+m)
def speed (d ℓ q : ℝ) := 2*(ℓ+d)*q

lemma extract {x : ℝ} (he : ∀ᶠ y in 𝓝 x, r + p*y + q*y^2 = 0) :
    r = 0 ∧ p = 0 ∧ q = 0 := by
  have h₁ := deriv_zero_near (g := fun y => p+2*q*y) (fun _ => by compute_derivative) he
  have h₂ := deriv_zero_near (g := fun _ => 2*q) (fun _ => by compute_derivative) h₁
  have hq : q = 0 := by linarith [h₂.self_of_nhds]
  have hp : p = 0 := by simpa [hq] using h₁.self_of_nhds
  exact ⟨by simpa [hq,hp] using he.self_of_nhds,hp,hq⟩

lemma residual (d k ℓ m : ℝ) (W : ℝ → ℝ → ℝ)
    (ha : Smooth I α) (hb : Smooth I β) (ht : t ∈ I) (x y : ℝ) :
    errorTerm radius 4 W t x + errorTerm (rate ℓ m) d (curve α β) t y -
      k*x*deriv (deriv (curve α β t)) y =
    (errorTerm radius 4 W t x - forcing d k m (α t) (β t) x) +
      (deriv α t-speed d ℓ (β t))*y + deriv β t * y^2 := by
  have he : time (curve α β) t y = deriv α t*y + deriv β t*y^2 :=
    ((((ha _ ht).differentiableAt (by simp)).hasDerivAt.mul_const y).add
      (((hb _ ht).differentiableAt (by simp)).hasDerivAt.mul_const (y^2))).deriv
  rw [errorTerm,errorTerm,he,L,L]
  rw [show curve α β t = sq (α t) (β t) from rfl,sq_second,sq_first]
  simp only [slope,rate,forcing,speed]
  ring

structure Triangular (U : Set Labels) (I : Set ℝ) (d k ℓ m : ℝ)
    (W : ℝ → ℝ → ℝ) (α β : ℝ → ℝ) : Prop where
  top : ∀ t ∈ I, deriv β t = 0
  middle : ∀ t ∈ I, deriv α t = speed d ℓ (β t)
  bottom : ∀ t ∈ I, ∀ x ∈ proj 0 U,
    errorTerm radius 4 W t x = forcing d k m (α t) (β t) x

variable {l : Labels → ℝ}

theorem triangular (ho : IsOpen U) (hn : U.Nonempty)
    (hw : Good (proj 0 U) I W) (ha : Smooth I α) (hb : Smooth I β) :
    Equations U I 4 d cross (base k ℓ m l) (mixed W (curve α β)) ↔
      Triangular U I d k ℓ m W α β := by
  rw [equations hw (curve_good ha hb)]
  constructor
  · intro he
    have h (t) (ht : t ∈ I) (x) (hx : x ∈ proj 0 U) :
        errorTerm radius 4 W t x - forcing d k m (α t) (β t) x = 0 ∧
        deriv α t-speed d ℓ (β t) = 0 ∧ deriv β t = 0 := by
      obtain ⟨z,hz,rfl⟩ := hx
      have hv : ∀ᶠ y in 𝓝 (z 1), Function.update z 1 y ∈ U :=
        (update_analytic z 1 (z 1)).continuousAt.eventually (ho.eventually_mem (by simpa using hz))
      apply extract (x := z 1)
      filter_upwards [hv] with y hy
      rw [←residual _ _ _ _ _ ha hb ht]
      simpa [pick] using sub_eq_zero.mpr (he _ ht _ hy)
    obtain ⟨z,hz⟩ := hn
    exact ⟨fun _ ht => (h _ ht _ (mem_proj 0 hz)).2.2,
      fun _ ht => sub_eq_zero.mp (h _ ht _ (mem_proj 0 hz)).2.1,
      fun _ ht _ hx => sub_eq_zero.mp (h _ ht _ hx).1⟩
  intro h t ht z hz
  apply sub_eq_zero.mp
  rw [residual _ _ _ _ _ ha hb ht,h.top t ht,h.middle t ht,h.bottom _ ht _ (mem_proj 0 hz)]
  ring

end Root
end Split
end Heat.Flows
