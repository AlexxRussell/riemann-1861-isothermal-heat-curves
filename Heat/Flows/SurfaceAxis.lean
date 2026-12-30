module

public import Heat.Flows.SurfaceInvariant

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

lemma Frame.fixed (h : Frame B a b g) (hw : AnalyticOnNhd ℝ w (a '' B))
    (hn : ∀ y ∈ B, w (a y) ≠ 0)
    (hv : ∀ y, ∀ hy : y ∈ B, ∃ (m z : Null.germs y) (κ : ℝ), Axis m κ ∧
      Line.grad m = z • Line.grad (Null.atPoint (h.first _ hy)) ∧ Line.evaluate y z ≠ 0 ∧
      z*z = Null.atPoint ((hw _ (mem_image_of_mem a hy)).comp (h.first _ hy))) :
    Fixed B a b g w := by
  refine ⟨h,hw,hn,?_,?_⟩
  · intro y hy
    obtain ⟨m,z,κ,hk,he,hz,hf⟩ := hv y hy
    have hb := h.second _ hy
    have hh := width_invariant hk (h.tangent hy he)
    rw [h.scale hy he,hf,show Umbilic.speed (Null.atPoint hb) = _ from germ_dot hb hb] at hh
    exact normal_zero (h.first _ hy) (((hw _ (mem_image_of_mem a hy)).comp (h.first _ hy)).mul
      (anaDot (anaGrad hb) (anaGrad hb))) he hz hh
  intro y hy
  obtain ⟨m,z,κ,hk,he,hz,hf⟩ := hv y hy
  have hh := hk.invariant (h.tangent hy he)
  rw [h.scale hy he,hf,Heat.Helmholtz.Cylinder.lap_at] at hh
  exact normal_zero (h.first _ hy) (((hw _ (mem_image_of_mem a hy)).comp (h.first _ hy)).mul
    (Snapshot.analytic_lap (h.second _ hy))) he hz hh

end Surface
end Transnormal
end Heat.Flows
