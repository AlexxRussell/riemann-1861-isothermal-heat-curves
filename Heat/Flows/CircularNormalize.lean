module

public import Heat.Flows.CircularSeparation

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

/-- The drift is affine in the tangential speed. Separability means
that the coefficient of that speed has zero radial derivative. -/
structure Separable (B : Set Point) (b : Scalar) (C D : Labels → ℝ) : Prop extends Patch B b where
  coefficient : AnalyticOnNhd ℝ C (pair r b '' B)
  flatCoeff : ∀ y ∈ B, step e₁ C (pair r b y) = 0
  driftEq : ∀ y ∈ B, laplacian b y = D (pair r b y) + C (pair r b y) * width b y

lemma Separable.transverse (h : Separable B b C D) (hc : IsPreconnected B) :
    ∃ c, AnalyticOnNhd ℝ c (b '' B) ∧ ∀ y ∈ B, C (pair r b y) = c (b y) := by
  apply Heat.Helmholtz.Fiber.Envelope.glue (w := C ∘ pair r b) h.dom hc (fun _ => h.openLabel)
  intro y hy
  exact h.normal_label hy (h.coefficient _ (mem_image_of_mem _ hy))
    ((h.dom.eventually_mem hy).mono fun _ hz => h.flatCoeff _ hz)

lemma Separable.normalize (h : Separable B b C D) (hu : Snapshot.System B I r b u) (hx : x ∈ B) :
    ∃ H : ℝ → ℝ, AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ s ∈ b '' B, 0 < deriv H s) ∧ Patch B (H ∘ b) ∧ Circular.levels B (H ∘ b) := by
  obtain ⟨c,hc,he⟩ := h.transverse hu.conn
  obtain ⟨ho,hp⟩ := h.toFrame.range hu.conn
  obtain ⟨H,hH⟩ := gauge ho hp (mem_image_of_mem b hx) hc
  obtain ⟨hk,hh⟩ := h.change hH.analytic hH.positive
  have hq : Patch B (H ∘ b) := ⟨hk,h.positive⟩
  have hs : Snapshot.System B I r (H ∘ b) u := by
    refine ⟨hk.chart,hu.conn,hu.time,hu.heat,?_,hu.spans⟩
    intro t ht y hy
    change basicOn (arc r (H ∘ b) B y) (u t)
    rw [← hh _ hy]
    exact hu.basic t ht _ hy
  let L := Function.invFunOn H (b '' B)
  let V : Labels → ℝ := fun z => deriv H (L (z 1)) * D ![z 0,L (z 1)]
  refine ⟨H,hH.analytic,hH.strict,hH.positive,hq,hq.levels hs (D := V) ?_⟩
  intro y hy
  have hm := mem_image_of_mem b hy
  have hi : L (H (b y)) = b y := hH.strict.injOn.leftInvOn_invFunOn hm
  change laplacian (H ∘ b) y = deriv H (L (H (b y))) * D ![r y,L (H (b y))]
  rw [hi,lap_scalar (h.second _ hy).contDiffAt (hH.analytic _ hm).contDiffAt,h.driftEq _ hy,
    he _ hy]
  unfold width pair
  linear_combination (gradient b y ⬝ᵥ gradient b y) * hH.equation _ hm

end Circular
end Transnormal
end Heat.Flows
