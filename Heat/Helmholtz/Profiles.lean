module

public import Heat.Helmholtz.Section
public import Heat.Weighted.Calculus

@[expose] public section

/-! Analytic descent to a single distance coordinate on the whole ball and
the radial ordinary differential equation for each Helmholtz mode. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b c : Scalar} {x p : Point} {B : Set Point} {A : Support} {z μ : ℝ} {F : ℝ → ℝ}

structure DistanceLabel (B : Set Point) (A : Support) (z : ℝ) : Prop where
  valid : A.Valid
  regular : ∀ x ∈ B, A.field x ≠ 0

structure RadialProfile (B : Set Point) (a : Scalar) (μ : ℝ) (A : Support) (z : ℝ)
    (F : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ F (A.dist z '' B)
  represents : EqOn a (F ∘ A.dist z) B
  equation : ∀ r ∈ A.dist z '' B, deriv (deriv F) r + (A.j / r) * deriv F r = μ * F r

namespace DistanceLabel
variable (h : DistanceLabel B A z)
include h

lemma ana (hx : x ∈ B) : AnalyticAt ℝ (A.dist z) x := Support.anaDist (h.regular _ hx) z

omit h in
lemma smooth_section (hb : MapsTo (A.retract z p) B B)
    (ha : AnalyticOnNhd ℝ a B) : AnalyticOnNhd ℝ (a ∘ A.sectionAt z p) (A.dist z '' B) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (ha (A.sectionAt z p (A.dist z x)) (hb hx)).comp (A.analytic_section z _ p)

lemma global_descent (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hb : MapsTo (A.retract z p) B B) (ha : AnalyticOnNhd ℝ a B)
    (he : ∀ x ∈ B, A.aligns a x) :
    EqOn a ((a ∘ A.sectionAt z p) ∘ A.dist z) B := by
  let P := A.retract z p
  have ht (x) (hx : x ∈ B) : AnalyticAt ℝ P x := A.analytic_retract z p (h.regular _ hx)
  have hg : ∀ᶠ y in 𝓝 p, ∃ r : ℝ, gradient a y = r • gradient (A.dist z) y :=
    (ho.eventually_mem hp).mono fun y hy =>
      Support.grad_aligned h.valid (h.regular y hy) (he y hy) z
  have hz := scalar_descent (h.ana hp) (Support.grad_ne h.valid (h.regular p hp) z)
    (ha _ hp) hg (ht _ hp).continuousAt (A.fixes z p)
    (Eventually.of_forall (Support.section_exact h.valid z (h.regular _ hp)))
  exact ha.eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℝ (a ∘ P) B from fun _ hx => (ha _ (hb hx)).comp (ht _ hx)) hc hp hz

lemma lap (hx : x ∈ B) (hf : AnalyticAt ℝ F (A.dist z x)) :
    laplacian (F ∘ A.dist z) x =
      deriv (deriv F) (A.dist z x) + (A.j / A.dist z x) * deriv F (A.dist z x) := by
  rw [Weighted.lap_scalar (h.ana hx).contDiffAt hf.contDiffAt,
    Support.unit_grad h.valid (h.regular x hx), Support.lap h.valid (h.regular x hx), mul_one,
    mul_comm]

lemma profile (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hb : MapsTo (A.retract z p) B B) (ha : EigenOn B a μ)
    (he : ∀ x ∈ B, A.aligns a x) :
    RadialProfile B a μ A z (a ∘ A.sectionAt z p) := by
  have hf := Reg.eigen_analytic ho ha
  have hh := smooth_section hb hf
  have hd := h.global_descent ho hc hp hb hf he
  refine ⟨hh,hd,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← h.lap hx (hh _ (mem_image_of_mem _ hx)),
    ← lap_congr (hd.eventuallyEq_of_mem (ho.mem_nhds hx)),ha.2 _ hx,hd hx]
  rfl

lemma gradient_formula (ho : IsOpen B) (hx : x ∈ B) (hf : RadialProfile B a μ A z F) :
    gradient a x = deriv F (A.dist z x) • gradient (A.dist z) x := by
  rw [grad_congr (hf.represents.eventuallyEq_of_mem (ho.mem_nhds hx)),
    Weighted.grad_scalar (h.ana hx).differentiableAt
      (hf.analytic _ (mem_image_of_mem _ hx)).differentiableAt]

lemma eigen (ho : IsOpen B) (hf : RadialProfile B a μ A z F) : EigenOn B a μ := by
  have ha (x) (hx : x ∈ B) : AnalyticAt ℝ F (A.dist z x) := hf.analytic _ (mem_image_of_mem _ hx)
  have he (x) (hx : x ∈ B) : a =ᶠ[𝓝 x] F ∘ A.dist z :=
    hf.represents.eventuallyEq_of_mem (ho.mem_nhds hx)
  constructor
  · intro x hx
    exact (((ha x hx).comp (h.ana hx)).congr (he x hx).symm).contDiffAt.contDiffWithinAt
  intro x hx
  rw [lap_congr (he x hx),h.lap hx (ha x hx),hf.equation _ (mem_image_of_mem _ hx),
    hf.represents hx]
  rfl

end DistanceLabel

end Heat.Helmholtz
