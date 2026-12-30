module

public import Heat.Flows.TranslationSpeedNormal
public import Heat.Flows.ObliqueTime
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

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

def Varying (B : Set Point) (a : Scalar) := ∃ x ∈ B, ∃ y ∈ B, speed a x ≠ speed a y

lemma varying_derivative (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : AnalyticOnNhd ℝ a B) (hv : Varying B a) : ∃ x ∈ B, gradient (square a) x ≠ 0 := by
  by_contra! hh
  have hd : DifferentiableOn ℝ (square a) B :=
    fun _ hx => (square_analytic (ha _ hx)).differentiableAt.differentiableWithinAt
  have he (x) (hx : x ∈ B) : fderiv ℝ (square a) x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [derivative_dot (square_analytic (ha _ hx)).differentiableAt,hh x hx,zero_dotProduct]
    rfl
  obtain ⟨c,h⟩ := ho.exists_is_const_of_fderiv_eq_zero hc hd he
  obtain ⟨x,hx,y,hy,hn⟩ := hv
  exact hn (sub_left_inj.mp (show speed a x - 1 = speed a y - 1 from (h x hx).trans (h y hy).symm))

namespace Axial
variable (H : Axial B a b)
include H

lemma positive (hx : x ∈ B) (hn : gradient (square a) x ≠ 0) : 0 < square a x := by
  refine (H.nonneg hx).lt_of_ne (fun he => hn ?_)
  have hm : IsLocalMin (square a) x := by
    filter_upwards [H.dom.eventually_mem hx] with y hy
    exact he.ge.trans (H.nonneg hy)
  apply dotProduct_self_eq_zero.mp
  rw [← derivative_dot (square_analytic (H.first _ hx)).differentiableAt,hm.fderiv_eq_zero]
  rfl

lemma patch (hc : IsPreconnected B) (hv : Varying B a) :
    ∃ (o : Point) (δ : ℝ), 0 < δ ∧ ball o δ ⊆ B ∧ Good (ball o δ) a := by
  obtain ⟨x,hx,hn⟩ := varying_derivative H.dom hc H.first hv
  have hh := (anaGrad (square_analytic (H.first _ hx))).continuousAt.eventually_ne hn
  obtain ⟨δ,hδ,he⟩ := Sharp.local_ball ((H.dom.eventually_mem hx).and hh)
  refine ⟨x,δ,hδ,fun _ hy => (he _ hy).1,?_⟩
  intro y hy
  obtain ⟨hm,hg⟩ := he y hy
  have hp := H.positive hm hg
  exact ⟨hp,logarithm_ne (H.first _ hm) hp hg⟩

lemma local_alternatives (hs : Snapshot.System B I a b u) (hi : IsPreconnected I)
    (hv : Varying B a) :
    ∃ (o : Point) (δ : ℝ), 0 < δ ∧ ball o δ ⊆ B ∧ Adapted (ball o δ) a (logarithm a) ∧
      ((∃ k d : ℝ, k ≠ 0 ∧ Third (ball o δ) a (logarithm a) k d) ∨
        ∃ k : ℝ, k ≠ 0 ∧ Fourth (ball o δ) a (logarithm a) k) := by
  obtain ⟨o,δ,hδ,he,hg⟩ := H.patch hs.conn hv
  obtain ⟨h₁,h₂⟩ := (H.restrict he (open_ball _ _)).system
    (Transnormal.Circular.Oblique.system_subset hs (open_ball _ _) (preconnected_ball _ _) he) hg
  exact ⟨o,δ,hδ,he,h₁,h₁.alternatives h₂ hi (mem_ball hδ)⟩

end Axial

end Spatial
end TranslationODE
end Heat.Flows
