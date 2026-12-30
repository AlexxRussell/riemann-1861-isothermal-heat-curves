module

public import Heat.Flows.TranslationSpeedFactor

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

variable {F : ℝ → ℝ}

lemma log_chart (hg : Good B a) (hc : Change B b (logarithm a) F) :
    Snapshot.Chart B a (logarithm a) := by
  refine ⟨H.dom,H.chart.left,fun _ hx =>
    (logarithm_analytic (H.first _ hx) (hg _ hx).1).contDiffAt,?_⟩
  intro x hx
  unfold Heat.Flows.regular
  rw [hc.grad H.dom (H.second _ hx) hx,map_smul]
  exact smul_ne_zero (hc.derivative _ (mem_image_of_mem _ hx)) (H.regular _ hx)

lemma log_rank (hg : Good B a) (hc : Change B b (logarithm a) F)
    (hs : U ⊆ B) (ho : IsOpen U) (hx : x ∈ U) :
    arcRank a (logarithm a) U x = 2 := by
  have he := ((hc.same a).restrict hs).ranks (H.chart.restrict ho hs)
    ((H.log_chart hg hc).restrict ho hs) hx
  exact he.1.symm.trans (H.varies U hs ho _ hx)

lemma log_mix (hc : Change B b (logarithm a) F) :
    basicOnArcs a (logarithm a) B (fun x => gradient a x ⬝ᵥ gradient (logarithm a) x) := by
  apply (hc.same a).basic
  intro p hp x hx y hy
  obtain ⟨hx',_,he⟩ := on_arc hx
  obtain ⟨hy',_,hf⟩ := on_arc hy
  have hm : gradient a x ⬝ᵥ gradient b x = gradient a y ⬝ᵥ gradient b y := H.mix p hp x hx y hy
  dsimp only
  rw [hc.grad H.dom (H.second _ hx') hx',hc.grad H.dom (H.second _ hy') hy',
    dotProduct_smul,dotProduct_smul,hm,he,hf]

end Axial

end Spatial
end TranslationODE
end Heat.Flows
