module

public import Heat.Flows.ObliqueIndependence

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

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

lemma Direction.collinear (h : Direction B b R) (ha : Patch B b) (hx : x ∈ B) (hy : y ∈ B)
    (he : pair r b x = pair r b y) : R.lat x * R.z y = R.lat y * R.z x := by
  obtain ⟨hr,hb⟩ := pair_eq_iff.mp he
  obtain ⟨P,_,hp⟩ := h.sine
  obtain ⟨Q,_,hq⟩ := h.cosine
  have hs : R.sine x = R.sine y := by rw [hp x hx,hp y hy,hb]
  have hc : R.cosine x = R.cosine y := by rw [hq x hx,hq y hy,hb]
  have hi := (Placement.size_pos (ha.positive _ hx) (h.away _ hx)).ne'
  have hj := (Placement.size_pos (ha.positive _ hy) (h.away _ hy)).ne'
  have hf : R.sine x * R.cosine y = R.sine y * R.cosine x := by rw [hs,hc]
  simp only [Placement.sine,Placement.cosine,Placement.rise,hr] at hf
  field_simp [hi,hj,(ha.positive _ hy).ne'] at hf
  linear_combination hf

lemma Direction.angle_fibres (h : Direction (ball o ρ) b R) (ha : Patch (ball o ρ) b)
    (hr : 0 < ρ) (hx : x ∈ ball o ρ) (hy : y ∈ ball o ρ) (he : pair r b x = pair r b y) :
    R.angle o x = R.angle o y := by
  have hc := Placement.clearance hr h.away
  have hi := (Polar.linear_bound hc (R.project_ball hx)).ne'
  have hj := (Polar.linear_bound hc (R.project_ball hy)).ne'
  rw [Placement.angle_apply,Placement.angle_apply,Polar.angle,Polar.angle]
  congr 2
  rw [div_eq_div_iff hi hj]
  simp only [Polar.area,Polar.projection,Placement.project,cons_val]
  linear_combination (R.z o ^ 2 + R.lat o ^ 2) * h.collinear ha hx hy he

end Oblique
end Circular
end Transnormal
end Heat.Flows
