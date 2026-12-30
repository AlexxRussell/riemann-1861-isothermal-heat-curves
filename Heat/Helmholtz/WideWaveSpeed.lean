module

public import Heat.Helmholtz.WideWaveMoving
public import Heat.Helmholtz.CylinderPlane

@[expose] public section

/-! A rank-one direction constant on any patch forces a fixed shear speed on the connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ r : ℝ}
open Line (pack)
open Fiber.Envelope (slope_ana shear)

open MixedWave (Stationary)

lemma speed_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (r : ℝ) :
    adv (tangent (shear a b r) b) (speedSq (shear a b r)) p =
      Cylinder.direction r ⬝ᵥ Helmholtz.first a b p := by
  have he : speedSq (shear a b r) =ᶠ[𝓝 p] fun y => Cylinder.direction r ⬝ᵥ Flows.gram a b y :=
    (ha.eventually_analyticAt.and hb.eventually_analyticAt).mono fun _ h =>
      (Cylinder.speed h.1 h.2 r).symm
  have hh : tangent (shear a b r) b p = tangent a b p := by
    simp only [tangent,Fiber.Envelope.shear_grad ha hb,map_add,LinearMap.add_apply,
      map_smul,LinearMap.smul_apply,cross_self,smul_zero,add_zero]
  rw [adv,hh,D_congr _ he]
  exact Z_dot a b (anaGram ha hb) _

lemma speed_zero (hp : wedge a b p 0 ≠ 0) (hd : disc (wedge a b p) = 0) :
    Cylinder.direction (Fiber.Envelope.slope a b p) ⬝ᵥ Helmholtz.first a b p = 0 := by
  obtain ⟨h₁,h₂⟩ := slope_eq hp hd
  have hw : wedge a b p = wedge a b p 0 • Cylinder.direction (Fiber.Envelope.slope a b p) := by
    apply Quadratic.three_coords
    · exact (mul_one _).symm
    · change wedge a b p 1 = _ * (2*_)
      rw [h₁];ring
    change wedge a b p 2 = _ * (_^2)
    rw [h₁] at h₂
    linarith
  have hz : wedge a b p ⬝ᵥ Helmholtz.first a b p = 0 := by
    rw [dotProduct_comm,wedge,dot_self_cross]
  rw [hw,smul_dotProduct,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hp

lemma fixed_speed (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ha : AnalyticOnNhd ℝ a B₀) (hb : AnalyticOnNhd ℝ b B₀) (hx : p ∈ B₀)
    (hp : wedge a b p 0 ≠ 0) (hd : ∀ y ∈ B₀, disc (wedge a b y) = 0)
    (he : ∀ᶠ y in 𝓝 p, Fiber.Envelope.slope a b y = r) :
    Stationary B₀ (shear a b r) b := by
  have h := anaCoord (anaWedge (ha _ hx) (hb _ hx)) 0
  have hh : AnalyticOnNhd ℝ (fun y => Cylinder.direction r ⬝ᵥ Helmholtz.first a b y) B₀ :=
    fun y hy => anaDot (A:=fun _ => Cylinder.direction r) analyticAt_const
      (anaFirst (ha y hy) (hb y hy))
  have hz : (fun y => Cylinder.direction r ⬝ᵥ Helmholtz.first a b y) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [ho.eventually_mem hx,h.continuousAt.eventually_ne hp,he] with y hy hp' he'
    rw [←he']
    exact speed_zero hp' (hd _ hy)
  intro y hy
  rw [speed_at (ha y hy) (hb y hy)]
  exact hh.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx hz hy

end WideWave

end Heat.Helmholtz.Rational
