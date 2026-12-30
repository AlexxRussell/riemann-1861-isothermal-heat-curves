module

public import Heat.Flows.TranslationSpeedAnalytic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz hiding speed
open Heat.Weighted
open Quadratic FiniteHeat
open Moving.Spatial (speed speed_analytic)
open scoped ContDiff

namespace Spatial
variable {B U : Set Point} {p x y o : Point} {ρ δ : ℝ} {a b f g : Scalar}
  {I : Set ℝ} {u : ℝ → Scalar} {k d : ℝ}

namespace Axial
variable (H : Axial B a b)
include H

lemma speed_fixed (hx : x ∈ B) : gradient (speed a) x 2 = 0 := by
  let e : Point := Pi.single (2 : Fin 3) 1
  have hd (v : Point) : D e (gradient a) x ⬝ᵥ v = 0 := by
    rw [D_grad_symm e v (H.first _ hx)]
    change D v (gradient a) x ⬝ᵥ Pi.single (2 : Fin 3) 1 = 0
    rw [dotProduct_single,mul_one,← D_coord v (anaGrad (H.first _ hx))]
    have he : (fun y => gradient a y 2) =ᶠ[𝓝 x] fun _ => 1 :=
      (H.dom.eventually_mem hx).mono H.translation
    rw [D_congr _ he,D_const]
  have hh : D e (speed a) x = 0 := by
    unfold speed
    rw [D_dot e (anaGrad (H.first _ hx)) (anaGrad (H.first _ hx)),hd,
      dotProduct_comm (gradient a x),hd,add_zero]
  rw [D_grad _ (speed_analytic (H.first _ hx))] at hh
  simpa only [e,dotProduct_single,mul_one] using hh

lemma square_fixed (hx : x ∈ B) : gradient (square a) x 2 = 0 := by
  have he : square a = fun y => 1*speed a y + (0:ℝ)*speed a y + (-1) := by
    funext y
    simp [square,sub_eq_add_neg]
  have ha := (speed_analytic (H.first _ hx)).differentiableAt
  rw [he,grad_affine ha ha]
  simp [H.speed_fixed hx]

lemma log_fixed (hx : x ∈ B) (hp : 0 < square a x) :
    gradient (logarithm a) x 2 = 0 := by
  simp [logarithm_grad (H.first _ hx) hp,H.square_fixed hx]

lemma log_basic : basicOnArcs a b B (logarithm a) := by
  intro z hz x hx y hy
  rw [logarithm,square,logarithm,square,H.leading z hz x hx y hy]

lemma vertical (hx : x ∈ B)
    (he : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hb : basicOnArcs a b B f)
    (hv : gradient f x 2 = 0) : ∃ c : ℝ, gradient f x = c • gradient b x := by
  obtain ⟨r,s,hh⟩ := H.chart.gradient_arc he hb hx
  have ht := hh x (mem_arc _ _ hx)
  rw [ht] at hv
  simp [H.translation _ hx,H.fixed _ hx] at hv
  exact ⟨s,by rw [ht,hv,zero_smul,zero_add]⟩

end Axial

end Spatial
end TranslationODE
end Heat.Flows
