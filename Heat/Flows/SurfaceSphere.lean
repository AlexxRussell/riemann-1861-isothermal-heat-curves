module

public import Heat.Flows.SurfaceRadius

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

open Heat.Helmholtz.Umbilic (walk walk_mul walk_add)
open Heat.Helmholtz.Singular (Axis affineLabel radiusLabel)
variable {m z : Null.germs x} {κ : ℝ}

variable {q : Point}

lemma Frame.sphere (h : Frame B (radius q) b (fun r => 2/r)) (hq : q ∉ B) :
    Fixed B (radius q) b (fun r => 2/r) (fun r => r^2) := by
  have hn (y) (hy : y ∈ B) : y ≠ q := ne_of_mem_of_not_mem hy hq
  apply h.fixed (fun _ _ => analyticAt_id.pow 2)
    (fun _ hy => pow_ne_zero 2 (radius_pos (hn _ hy)).ne')
  intro y hy
  refine ⟨radiusLabel y q,Null.atPoint (h.first _ hy),1,Or.inr ⟨rfl,q,rfl⟩,?_,
    (radius_pos (hn y hy)).ne',?_⟩
  · rw [Singular.radius_grad,Line.grad_at]
    funext i
    let F := fun z : Point => z i - q i
    have hh : AnalyticAt ℝ F y := (anaCoord (A := fun z : Point => z) analyticAt_id i).sub analyticAt_const
    apply (Null.eq_iff hh ((h.first _ hy).mul (anaCoord (anaGrad (h.first _ hy)) i))).mpr
    filter_upwards [h.dom.mem_nhds hy] with z hz
    exact (congrFun (radius_gradient (hn z hz)) i).symm
  apply (Null.eq_iff ((h.first _ hy).mul (h.first _ hy)) ((h.first _ hy).pow 2)).mpr
  filter_upwards with z
  exact (sq _).symm

lemma fixed_radius (hu : Snapshot.System B I (radius q) b u) (hq : q ∉ B)
    (hb : AnalyticOnNhd ℝ b B) (ht : ∀ y ∈ B, (y-q) ⬝ᵥ gradient b y = 0)
    (hv : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank (radius q) b U y = 2) :
    Fixed B (radius q) b (fun r => 2/r) (fun r => r^2) := by
  have hn (y) (hy : y ∈ B) : y ≠ q := ne_of_mem_of_not_mem hy hq
  apply Frame.sphere _ hq
  refine ⟨hu.dom,fun _ hy => radius_analytic (hn _ hy),hb,hu.reg,
    fun _ hy => radius_unit (hn _ hy),?_,fun _ hy => radius_lap (hn _ hy),?_,hv⟩
  · intro y hy
    have he := ht _ hy
    rw [← radius_gradient (hn _ hy),smul_dotProduct,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (radius_pos (hn _ hy)).ne'
  rintro _ ⟨y,hy,rfl⟩
  exact analyticAt_const.div analyticAt_id (radius_pos (hn _ hy)).ne'

theorem sphere (hu : Snapshot.System B I (radius q) b u) (hx : x ∈ B) (hq : q ∉ B)
    (hb : AnalyticOnNhd ℝ b B) (ht : ∀ y ∈ B, (y-q) ⬝ᵥ gradient b y = 0)
    (hv : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank (radius q) b U y = 2) :
    ∃ (H : ℝ → ℝ) (μ η : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ r ∈ b '' B, 0 < deriv H r) ∧ Sphere B (radius q) (H ∘ b) μ η :=
  (fixed_radius hu hq hb ht hv).orthogonal hu hx

end Surface
end Transnormal
end Heat.Flows
