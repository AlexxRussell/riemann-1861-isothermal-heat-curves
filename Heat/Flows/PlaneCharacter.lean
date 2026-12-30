module

public import Heat.Flows.PlaneWaves

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

open Heat.Weighted

/-- A plane phase is constant modulo one full turn on each
identified fibre. No condition on individual components is needed. -/
def character (B : Set Point) (E : Point → Point → Prop) (w : Point) :=
  ∀ x ∈ B, ∀ y ∈ B, E x y → ∃ n : ℤ, w ⬝ᵥ x = w ⬝ᵥ y + n * (2 * π)

theorem character.mul (h : character B E w) (m : ℤ) :
    character B E ((m:ℝ) • w) := by
  intro x hx y hy he
  obtain ⟨n,hn⟩ := h x hx y hy he
  refine ⟨m*n,?_⟩
  rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,hn,Int.cast_mul]
  ring

theorem character.affine (h : character B E w) (c : ℝ) :
    descends B E (sin ∘ plane w c) ∧ descends B E (cos ∘ plane w c) := by
  have hh (x) (hx : x ∈ B) (y) (hy : y ∈ B) (he : E x y) :
      ∃ n : ℤ, plane w c x = plane w c y + n * (2*π) := by
    obtain ⟨n,hn⟩ := h x hx y hy he
    refine ⟨n,?_⟩
    unfold plane
    rw [hn]
    ring
  constructor
  · intro x hx y hy he
    obtain ⟨n,hn⟩ := hh x hx y hy he
    rw [Function.comp_apply,hn,sin_add_int_mul_two_pi,Function.comp_apply]
  intro x hx y hy he
  obtain ⟨n,hn⟩ := hh x hx y hy he
  rw [Function.comp_apply,hn,cos_add_int_mul_two_pi,Function.comp_apply]

theorem character.detect (h : character B E w) (x : Point) (hd : w ⬝ᵥ d ≠ 0) :
    visible B E x d (-(w ⬝ᵥ w)) := by
  let c := -(w ⬝ᵥ x)
  refine ⟨_,(sine_mode w c).onSet B,(h.affine c).1,?_⟩
  rw [grad_scalar ((plane_analytic _ _ _).differentiableAt) differentiableAt_sin,Real.deriv_sin,
    plane_grad,show plane w c x = 0 from add_neg_cancel _,cos_zero,one_smul]
  exact hd

theorem character.infinite (h : character B E w) (ho : IsOpen B) (hx : x ∈ B)
    (hi : IsOpen I) (ht : I.Nonempty) (hd : w ⬝ᵥ d ≠ 0) :
    ¬ FiniteDimensional ℝ (traces B E I x d) := by
  intro hf
  have hp := dot_pos (show w ≠ 0 from fun hw => hd (by simp [hw]))
  let u (n : ℕ) := ((n:ℝ)+1) • w
  let g (n : ℕ) := -(u n ⬝ᵥ u n)
  have h₁ : Function.Injective g := by
    intro m n he
    simp only [g,u,smul_dotProduct,dotProduct_smul,smul_eq_mul,neg_inj] at he
    have hh : (m:ℝ)+1 = (n:ℝ)+1 := by
      rw [←mul_assoc,←mul_assoc] at he
      have hs := mul_right_cancel₀ hp.ne' he
      nlinarith [(show (0:ℝ) ≤ m from Nat.cast_nonneg m),(show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
    exact_mod_cast add_right_cancel hh
  apply (infinite_range_of_injective h₁)
  apply (finite_spectrum ho hi ht hx hf).subset
  rintro _ ⟨n,rfl⟩
  have hm : character B E (u n) := by simpa [u] using h.mul ((n:ℤ)+1)
  apply hm.detect
  unfold u
  rw [smul_dotProduct,smul_eq_mul]
  exact mul_ne_zero (by positivity) hd

end Frequencies
end Heat.Flows
