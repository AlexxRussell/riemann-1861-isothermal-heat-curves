module

public import Heat.Flows.ShearMotionSystem
public import Heat.Flows.SurfaceIntegral

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

/-- A scalar coordinate in which the given velocity is one. -/
structure Clock (a F : ℝ → ℝ) (J : Set ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ F J
  velocity : ∀ t ∈ J, deriv F t * a t = 1
  injective : InjOn F J

lemma interval (ho : IsOpen B) (hc : IsPreconnected B) (hf : AnalyticOnNhd ℝ f B)
    (hn : ∀ x ∈ B, gradient f x ≠ 0) : IsOpen (f '' B) ∧ IsPreconnected (f '' B) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,hc.image f hf.continuousOn⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (Fiber.Envelope.open_label (hf y hy) (hn y hy)).recover (fun v => v ∈ f '' B)
    ((ho.eventually_mem hy).mono fun _ hx => mem_image_of_mem _ hx)

lemma clock (ho : IsOpen J) (hc : IsPreconnected J) (ht : t ∈ J)
    (ha : AnalyticOnNhd ℝ a J) (hn : ∀ t ∈ J, a t ≠ 0) :
    ∃ F, Clock a F J := by
  have hf : AnalyticOnNhd ℝ (fun x => (a x)⁻¹) J := fun _ hx => (ha _ hx).inv (hn _ hx)
  have hg := Surface.integral ho hc ht hf
  have hd (x) (hx : x ∈ J) :=
    (Split.primitive_deriv ho hc ht hf.continuousOn hx).deriv
  refine ⟨_,hg,fun _ hx => ?_,injective hc hg (fun _ hx => ?_)⟩
  · rw [hd _ hx,inv_mul_cancel₀ (hn _ hx)]
  rw [hd _ hx]
  exact inv_ne_zero (hn _ hx)

end Directed
end Spatial
end Moving
end Heat.Flows
