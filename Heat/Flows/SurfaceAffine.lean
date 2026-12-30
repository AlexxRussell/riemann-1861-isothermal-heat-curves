module

public import Heat.Flows.SurfaceAngular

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

/-- Only one time with nonzero tangential coefficient is needed. Fixing
the first coordinate gives the affine equation on a neighbourhood. Analytic
continuation then transports both constants to the whole spatial domain. -/
theorem Normalized.affine (h : Normalized B a b g w d) (hu : Snapshot.System B I a b u)
    (hx : x ∈ B) : ∃ μ η : ℝ, ∀ y ∈ B, bend a b w y = μ * b y + η := by
  have hs : solves B (arcs B a b) I u :=
    ⟨hu.heat,fun _ ht => arcs_iff.mpr (hu.basic _ ht)⟩
  obtain ⟨L,M,hL,hM,hl,he⟩ := (Transnormal.classification h.line hu.conn hu.time
    Six.Pencil.Fits.arc).mp hs
  obtain ⟨t,ht,hn⟩ := active_time h.toFrame hu hx hL hM he
  let μ := w (a x) * (time M t (a x) - radial g (M t) (a x)) / M t (a x)
  let η := w (a x) * (time L t (a x) - radial g (L t) (a x)) / M t (a x)
  have hf : AnalyticOnNhd ℝ (bend a b w) B := fun y hy =>
    ((h.weight _ (mem_image_of_mem a hy)).comp (h.first _ hy)).mul (Snapshot.analytic_lap (h.second _ hy))
  have hg : AnalyticOnNhd ℝ (fun y => μ * b y + η) B := fun _ hy =>
    (analyticAt_const.mul (h.second _ hy)).add analyticAt_const
  refine ⟨μ,η,hf.eqOn_of_preconnected_of_eventuallyEq hg hu.conn hx ?_⟩
  have hp : ContinuousAt (pair (fun _ => a x) b) x :=
    pair_continuous continuousAt_const (h.second _ hx).continuousAt
  have hz : pair a b '' B ∈ 𝓝 (pair (fun _ => a x) b x) :=
    (Transnormal.image h.line hu.conn).1.mem_nhds (mem_image_of_mem (pair a b) hx)
  filter_upwards [h.dom.mem_nhds hx,hp.preimage_mem_nhds hz] with y hy hq
  let q := pair (fun _ => a x) b y
  have h₀ := hl t ht q hq
  rw [evaluate (hL.spatial _ ht _ (mem_image_of_mem a hx))
    (hM.spatial _ ht _ (mem_image_of_mem a hx))] at h₀
  exact (h.equation _ hy).trans (extract (h.nonzero _ hx) hn (d := d) (s := b y)
    (l := time L t (a x)) (e := time M t (a x))
    (α := radial g (L t) (a x)) (β := radial g (M t) (a x)) h₀)

theorem Fixed.orthogonal (h : Fixed B a b g w) (hu : Snapshot.System B I a b u) (hx : x ∈ B) :
    ∃ (H : ℝ → ℝ) (μ η : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ r ∈ b '' B, 0 < deriv H r) ∧
      Orthogonal B a (H ∘ b) g (fun r => μ / w r) (fun r => η / w r) := by
  obtain ⟨H,d,ha,hc,hn,hk,hs⟩ := h.normalize hu hx
  obtain ⟨μ,η,he⟩ := hk.affine hs hx
  refine ⟨H,μ,η,ha,hc,hn,h.dom,h.first,hk.second,hk.reg,h.unit,hk.perpendicular,
    h.drift,?_,hk.varies⟩
  intro y hy
  have hh := he y hy
  unfold bend at hh
  rw [div_mul_eq_mul_div,← add_div,eq_div_iff (h.nonzero _ hy),mul_comm]
  exact hh

end Surface
end Transnormal
end Heat.Flows
