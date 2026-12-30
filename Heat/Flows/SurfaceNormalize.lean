module

public import Heat.Flows.SurfaceLaw
public import Heat.Flows.SurfaceIntegral
public import Heat.Weighted.Calculus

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

structure Normalized (B : Set Point) (a b : Scalar) (g w d : ℝ → ℝ) : Prop extends Frame B a b g where
  weight : AnalyticOnNhd ℝ w (a '' B)
  nonzero : ∀ y ∈ B, w (a y) ≠ 0
  equation : ∀ y ∈ B, bend a b w y = d (b y)

lemma Frame.chart (h : Frame B a b g) : Snapshot.Chart B a b :=
  ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,fun _ hx => (h.second _ hx).contDiffAt,h.reg⟩

lemma Frame.change (h : Frame B a b g) (ha : AnalyticOnNhd ℝ c (b '' B))
    (hn : ∀ r ∈ b '' B, 0 < deriv c r) :
    Frame B a (c ∘ b) g ∧ ∀ y ∈ B, arc a b B y = arc a (c ∘ b) B y := by
  have hc (x) (hx : x ∈ B) := ha _ (mem_image_of_mem b hx)
  have hf : AnalyticOnNhd ℝ (c ∘ b) B := fun _ hx => (hc _ hx).comp (h.second _ hx)
  have hd (x) (hx : x ∈ B) :=
    Heat.Weighted.grad_scalar (h.second _ hx).differentiableAt (hc _ hx).differentiableAt
  have hr (x) (hx : x ∈ B) : regular a (c ∘ b) x := by
    rw [regular,hd _ hx,map_smul]
    exact smul_ne_zero (hn _ (mem_image_of_mem b hx)).ne' (h.reg _ hx)
  have he (U) (hs : U ⊆ B) (ho : IsOpen U) (x) (hx : x ∈ U) :=
    (h.chart.restrict ho hs).change (f := a) (g := c ∘ b)
      (fun _ hy => (h.first _ (hs hy)).contDiffAt) (fun _ hy => (hf _ (hs hy)).contDiffAt)
      (on_components (fun _ _ _ _ he => (pair_eq_iff.mp he).1))
      (on_components (fun _ _ _ _ he => congrArg c (pair_eq_iff.mp he).2)) hx (hr _ (hs hx))
  refine ⟨⟨h.dom,h.first,hf,hr,h.unit,?_,h.drift,h.analytic,?_⟩,
    fun x hx => (he _ Subset.rfl h.dom _ hx).1⟩
  · intro x hx
    rw [hd _ hx,dotProduct_smul,h.perpendicular _ hx,smul_zero]
  intro U hs ho x hx
  exact (he U hs ho x hx).2.1.symm.trans (h.varies U hs ho x hx)

lemma Frame.range (h : Frame B a b g) (hb : IsPreconnected B) :
    IsOpen (b '' B) ∧ IsPreconnected (b '' B) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,hb.image b h.second.continuousOn⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (h.openLabel hy).recover (fun r => r ∈ b '' B)
    ((h.dom.eventually_mem hy).mono fun _ hx => mem_image_of_mem _ hx)

lemma Fixed.normalize (h : Fixed B a b g w) (hu : Snapshot.System B I a b u) (hx : x ∈ B) :
    ∃ H d : ℝ → ℝ, AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ r ∈ b '' B, 0 < deriv H r) ∧ Normalized B a (H ∘ b) g w d ∧
      Snapshot.System B I a (H ∘ b) u := by
  obtain ⟨c,D,hc,_,hl⟩ := h.law hu
  obtain ⟨ho,hp⟩ := h.range hu.conn
  obtain ⟨H,hH⟩ := gauge ho hp (mem_image_of_mem b hx) hc
  obtain ⟨hk,he⟩ := h.change hH.analytic hH.positive
  let d := (deriv H * D) ∘ Function.invFunOn H (b '' B)
  refine ⟨H,d,hH.analytic,hH.strict,hH.positive,⟨hk,h.weight,h.nonzero,?_⟩,
    hk.chart, hu.conn, hu.time, hu.heat,?_,hu.spans⟩
  · intro y hy
    have hm := mem_image_of_mem b hy
    have hq := hH.equation _ hm
    have hr := hl _ hy
    unfold bend rate width at hr
    unfold bend d
    rw [Function.comp_apply,Function.comp_apply,hH.strict.injOn.leftInvOn_invFunOn hm,
      Pi.mul_apply,Heat.Weighted.lap_scalar (h.second _ hy).contDiffAt
        (hH.analytic _ hm).contDiffAt]
    linear_combination deriv H (b y) * hr + w (a y) * (gradient b y ⬝ᵥ gradient b y) * hq
  intro t ht y hy
  change basicOn (arc a (H ∘ b) B y) (u t)
  rw [← he _ hy]
  exact hu.basic t ht _ hy

end Surface
end Transnormal
end Heat.Flows
