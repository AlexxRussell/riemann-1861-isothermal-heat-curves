module

public import Heat.Flows.ObliqueAngle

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

lemma Direction.change (h : Direction (ball o ρ) b R) (ha : Patch (ball o ρ) b) (hr : 0 < ρ)
    (hs : U ⊆ ball o ρ) (ho : IsOpen U) (hx : x ∈ U) :
    arc r b U x = arc r (R.angle o) U x ∧ arcRank r b U x = arcRank r (R.angle o) U x := by
  have hc := Placement.clearance hr h.away
  have hb : basicOnArcs r b U (R.angle o) :=
    on_components fun _ hy _ hz he => h.angle_fibres ha hr (hs hy) (hs hz) he
  obtain ⟨he,hf,_⟩ := (patch ha ho hs).chart.change (f := r) (g := R.angle o)
    (fun _ hy => (ha.first _ (hs hy)).contDiffAt)
    (fun _ hy => (Placement.angle_analytic hr hc (hs hy)).contDiffAt)
    (on_components (fun _ _ _ _ he => (pair_eq_iff.mp he).1)) hb hx
    (Placement.angle_independent hr hc (hs hx) (ha.positive _ (hs hx)))
  exact ⟨he,hf⟩

lemma Direction.fits (h : Direction (ball o ρ) b R) (ha : Patch (ball o ρ) b) (hr : 0 < ρ)
    (he : Six.Pencil.Fits (ball o ρ) r b E) :
    Six.Pencil.Fits (ball o ρ) r (R.angle o) E := by
  constructor
  · intro x hx y hy ht
    apply he.lower _ hx _ hy
    rw [arcs,(h.change ha hr Subset.rfl ha.dom hx).1]
    exact ht
  intro x hx y hy ht
  have hf := he.upper _ hx _ hy ht
  exact pair_eq_iff.mpr ⟨(pair_eq_iff.mp hf).1,h.angle_fibres ha hr hx hy hf⟩

theorem Direction.chart (h : Direction (ball o ρ) b R) (ha : Patch (ball o ρ) b)
    (hr : 0 < ρ) : Crossed.Chart (ball o ρ) r (R.angle o) := by
  have hc := Placement.clearance hr h.away
  refine ⟨ha.dom,ha.first,fun _ hy => Placement.angle_analytic hr hc hy,
    fun _ hy => Placement.angle_independent hr hc hy (ha.positive _ hy),?_,?_⟩
  · intro y hy
    exact ⟨_,Placement.angle_gram hr hc hy (ha.positive _ hy),
      by rw [Placement.angle_drift hr hc hy (ha.positive _ hy),Pi.zero_apply,smul_zero,add_zero]⟩
  intro U hs ho x hx
  exact (h.change ha hr hs ho hx).2.symm.trans (ha.varies U hs ho x hx)

end Oblique
end Circular
end Transnormal
end Heat.Flows
