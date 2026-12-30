module

public import Heat.Flows.ObliqueLeading

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

lemma branch_subset (hg : Polar.Branch B θ) (ho : IsOpen U) (hs : U ⊆ B) :
    Polar.Branch U θ :=
  ⟨ho,fun _ hy => hg.away _ (hs hy),hg.ana.mono hs,fun _ hy => hg.x _ (hs hy),
    fun _ hy => hg.y _ (hs hy)⟩

structure Active (B : Set Point) (b : Scalar) (N : Relations) : Prop extends Region B b N where
  leading : ∀ y ∈ B, N.p (b y) ≠ 0
  height : ∀ y ∈ B, verticalSq b y ≠ 0

lemma Active.shrink (h : Active B b N) (ho : IsOpen U) (hs : U ⊆ B) : Active U b N :=
  ⟨h.toRegion.restrict ho hs,fun _ hy => h.leading _ (hs hy),fun _ hy => h.height _ (hs hy)⟩

lemma Region.active (h : Region B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    ∃ U ⊆ B, IsConnected U ∧ Active U b N := by
  obtain ⟨y,hy,hn⟩ := h.leading hg hx
  obtain ⟨z,hz,hp,hv⟩ : ∃ z ∈ B, N.p (b z) ≠ 0 ∧ verticalSq b z ≠ 0 := by
    by_cases hs : verticalSq b y = 0
    · obtain ⟨z,hz,he⟩ := h.vertical hy
      exact ⟨z,(on_arc hz).1,by rwa [(on_arc hz).2.2],by rwa [hs] at he⟩
    exact ⟨y,hy,hn,hs⟩
  have ha := (h.smooth _ hz).1.continuousAt.comp (h.second _ hz).continuousAt
  obtain ⟨U,ho,hc,hu,hs⟩ := neighborhood_ball ((h.dom.eventually_mem hz).and
    ((ha.eventually_ne hp).and ((vertical_ana (h.second _ hz)).continuousAt.eventually_ne hv)))
  have hU : U ⊆ B := fun _ hw => (hs _ hw).1
  exact ⟨U,hU,⟨⟨z,hu⟩,hc⟩,h.restrict ho hU,fun _ hw => (hs _ hw).2.1,
    fun _ hw => (hs _ hw).2.2⟩

lemma Active.rate (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    N.m (b x) = deriv N.p (b x) := by
  have hh := (h.coefficients hg hx).1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero two_ne_zero (h.leading _ hx)))

lemma Active.rate_near (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    N.m =ᶠ[𝓝 (b x)] deriv N.p :=
  (h.openLabel hx).recover (fun t => N.m t = deriv N.p t)
    ((h.dom.eventually_mem hx).mono fun _ hy => h.rate hg hy)

end Oblique
end Circular
end Transnormal
end Heat.Flows
