module

public import Heat.Flows.TranslationSpeedPatch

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

lemma extend_real (hc : IsPreconnected B) (hx : o ∈ U) (ho : IsOpen U) (hs : U ⊆ B)
    (ha : AnalyticOnNhd ℝ f B) (hb : AnalyticOnNhd ℝ g B)
    (he : EqOn f g U) : EqOn f g B :=
  ha.eqOn_of_preconnected_of_eventuallyEq hb hc (hs hx)
    (he.eventuallyEq_of_mem (ho.mem_nhds hx))

lemma Adapted.square_eq (h : Adapted B a b) (hx : x ∈ B) :
    square a x = exp (b x)^2 := by
  rw [square,speed,h.scale _ hx]
  ring

lemma Adapted.square_pos (h : Adapted B a b) (hx : x ∈ B) : 0 < square a x := by
  rw [h.square_eq hx]
  positivity

open Disk Transnormal.Translation.Conformal

lemma subset_disk (he : ball o δ ⊆ ball p ρ) : disk o δ ⊆ disk p ρ := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := onto hz
  exact projection (he hx)

lemma Axial.harmonic (H : Axial (ball p ρ) a b) (hδ : 0 < δ) (he : ball o δ ⊆ ball p ρ)
    (ht : Third (ball o δ) a f k d) : Harmonic p ρ (horizontal a) := by
  have hh : EqOn (laplacian a) (fun _ => 0) (ball p ρ) :=
    extend_real (preconnected_ball _ _) (mem_ball hδ) (open_ball _ _) he
      (fun _ hx => Fiber.anaLap (H.first _ hx)) (fun _ _ => analyticAt_const)
        (fun x hx => ht.1 x hx)
  exact ⟨fun _ hx => H.horizontal_analytic hx,fun _ hx => H.horizontal_fixed hx,
    fun _ hx => (H.horizontal_lap hx).trans (hh hx)⟩

end Spatial
end TranslationODE
end Heat.Flows
