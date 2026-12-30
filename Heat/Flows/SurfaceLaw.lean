module

public import Heat.Flows.SurfaceParallel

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

namespace Surface
variable {g w c d : ℝ → ℝ} {P Q R T : Labels → ℝ} {y : Point}
open Heat.Helmholtz.Fiber.Envelope

/-- Both coefficients are analytic functions of the transverse coordinate
on its full range. There is no assumption that its level sets are connected. -/
theorem Fixed.law (h : Fixed B a b g w) (hu : Snapshot.System B I a b u) :
    ∃ c d : ℝ → ℝ, AnalyticOnNhd ℝ c (b '' B) ∧ AnalyticOnNhd ℝ d (b '' B) ∧
      ∀ x ∈ B, bend a b w x = c (b x) * rate a b w x + d (b x) := by
  choose! P Q hm using fun x hx => h.model hu (x := x) hx
  let C (x) := P x (pair a b x)
  let D (x) := Q x (pair a b x)
  have hl (x) (hx : x ∈ B) : LocalProfile b C x ∧ LocalProfile b D x := by
    have hn := (h.dom.eventually_mem hx).and ((hm x hx).near h.toFrame hx)
    obtain ⟨l,h₁,he⟩ := h.normal_label hx (hm x hx).1
      (hn.mono fun _ hy => (h.parallel hy.1 hy.2).1)
    obtain ⟨m,h₂,hf⟩ := h.normal_label hx (hm x hx).2.1
      (hn.mono fun _ hy => (h.parallel hy.1 hy.2).2)
    refine ⟨⟨l,h₁,?_⟩,m,h₂,?_⟩
    · filter_upwards [hn,he] with y hy hw
      exact (h.unique hy.1 (hm _ hy.1) hy.2).1.trans hw
    filter_upwards [hn,hf] with y hy hw
    exact (h.unique hy.1 (hm _ hy.1) hy.2).2.trans hw
  obtain ⟨c,hc,h₁⟩ := Heat.Helmholtz.Fiber.Envelope.glue h.dom hu.conn
    (fun _ => h.openLabel) (fun _ hx => (hl _ hx).1)
  obtain ⟨d,hd,h₂⟩ := Heat.Helmholtz.Fiber.Envelope.glue h.dom hu.conn
    (fun _ => h.openLabel) (fun _ hx => (hl _ hx).2)
  refine ⟨c,d,hc,hd,fun x hx => ?_⟩
  rw [← h₁ _ hx,← h₂ _ hx]
  exact (hm x hx).2.2.self_of_nhds

end Surface
end Transnormal
end Heat.Flows
