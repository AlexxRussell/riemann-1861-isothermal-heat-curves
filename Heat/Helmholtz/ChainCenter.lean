module

public import Heat.Helmholtz.ChainRoute

@[expose] public section

/-! Exact off-centre continuation on a Euclidean ball by any prescribed finite route to the centre. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

variable {D : Route (ball p R) o p}

def Route.Test (D : Route (ball p R) o p) (P Q T : Jets) :=
  ∃ A B C, D.Check P A ∧ D.Check Q B ∧ D.Check T C ∧
    Taylor.Test (ball p R) p (fun S => Growth S R) A B C

lemma arrive (h : D.Check P S) (hg : Growth S R) (hf : HasFPowerSeriesAt f P o)
    (he : ∀ᶠ y in 𝓝 o, laplacian f y = μ*f y) :
    EigenOn (ball p R) (extension p S) μ ∧ extension p S =ᶠ[𝓝 o] f := by
  have hm : Mode o P μ := ⟨f,hf,he⟩
  have hc := Route.chain h
  have hu := (hc.mode hm).realize hg
  exact ⟨hu,(hc.back hm hu (EventuallyEq.refl _ _)).trans (extension_germ hf)⟩

lemma at_center (D : Route (ball p R) o p) (hr : 0 < R)
    (hf : HasFPowerSeriesAt f P o) (hg : EigenOn (ball p R) g μ) (hm : g =ᶠ[𝓝 o] f) :
    ∃ S, D.Check P S ∧ Growth S R ∧ ∀ x ∈ ball p R, g =ᶠ[𝓝 x] extension p S := by
  obtain ⟨S,hs,he⟩ := D.follow (open_ball _ _) hg (hf.congr hm.symm)
  exact ⟨S,hs,(ball_law hr).unique he hg (EventuallyEq.refl _ _)⟩

theorem route_iff (D : Route (ball p R) o p) (ho : o ∈ ball p R)
    (hb : IsOpen B) (hp : o ∈ B) (h : Triple B a b c μ ν σ)
    (ha : HasFPowerSeriesAt a P o) (hd : HasFPowerSeriesAt b Q o) (he : HasFPowerSeriesAt c T o) :
    Extends (ball p R) o a b c μ ν σ ↔ D.Test P Q T := by
  constructor
  · rintro ⟨A,E,F,ht,m₁,m₂,m₃⟩
    obtain ⟨S₁,h₁,g₁,e₁⟩ := at_center D ho.1 ha ht.first m₁
    obtain ⟨S₂,h₂,g₂,e₂⟩ := at_center D ho.1 hd ht.second m₂
    obtain ⟨S₃,h₃,g₃,e₃⟩ := at_center D ho.1 he ht.third m₃
    refine ⟨S₁,S₂,S₃,h₁,h₂,h₃,g₁,g₂,g₃,fun x hx => ?_⟩
    exact (plane_iff.mp ((plane_congr (e₁ x hx) (e₂ x hx) (e₃ x hx)).mp (ht.rank x hx))).2
  rintro ⟨S₁,S₂,S₃,h₁,h₂,h₃,g₁,g₂,g₃,hz⟩
  obtain ⟨u,m₁⟩ := arrive h₁ g₁ ha (lap_germ hb hp h.first)
  obtain ⟨v,m₂⟩ := arrive h₂ g₂ hd (lap_germ hb hp h.second)
  obtain ⟨w,m₃⟩ := arrive h₃ g₃ he (lap_germ hb hp h.third)
  exact ⟨_,_,_,triple_from_minors (open_ball _ _) (preconnected_ball _ _) ho hb hp h u v w
    ⟨m₁,m₂,m₃⟩ hz,m₁,m₂,m₃⟩

end Heat.Helmholtz.Taylor
