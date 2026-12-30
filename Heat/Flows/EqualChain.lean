module

public import Heat.Flows.EqualPowers

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


lemma stable_powers {c l : ℝ} (ho : IsOpen B) (hf : spatial B (fibres a b) f)
    (hg : ∀ y ∈ B, gradient f y ⬝ᵥ gradient f y = c*f y) (hl : ∀ y ∈ B, laplacian f y = l) (n : ℕ) : stable B (fibres a b) (fun y => f y ^ n) := by
  induction n with
  | zero => simpa using stable.const B (fibres a b) 1
  | succ n ih =>
    have hs : stable B (fibres a b) (laplacian (fun y => f y ^ (n+1))) := by
      have hs : stable B (fibres a b) (fun y => (((n:ℝ)+1)*(c*n+l)) * f y ^ n) := by
        simpa using ih.linear ih ho (((n:ℝ)+1)*(c*n+l)) 0
      exact hs.congr ho (fun y hy => (power_step (hf.1 y hy) (hg y hy) (hl y hy) n).symm)
    intro i
    cases i with
    | zero =>
      exact ⟨fun y hy => (hf.1 y hy).pow _,fun _ hx _ hy he => congrArg (· ^ (n+1)) (hf.2 _ hx _ hy he)⟩
    | succ i => exact hs i

open Fields

/-- A spatial observable whose powers form a full Laplacian chain. -/
structure Radial (B : Set Point) (a b f : Scalar) (c : ℝ) where
  dom : IsOpen B
  spatial : FiniteHeat.spatial B (fibres a b) f
  ana : ∀ y, AnalyticAt ℝ f y
  square : ∀ y, gradient f y ⬝ᵥ gradient f y = c*f y
  lap : ∀ y, laplacian f y = c
  pos : 0 < c

/-- The squared distance has constant Laplacian on the domain.
The two positive constants can differ, as they do for spheres or planes. -/
structure Ladder (B : Set Point) (a b f : Scalar) (c l : ℝ) where
  dom : IsOpen B
  spatial : FiniteHeat.spatial B (fibres a b) f
  square : ∀ y ∈ B, gradient f y ⬝ᵥ gradient f y = c*f y
  lap : ∀ y ∈ B, laplacian f y = l
  pos : 0 < c
  strict : 0 < l

namespace Ladder

variable {c l : ℝ} (h : Ladder B a b f c l)

def mode (n : ℕ) : core h.dom (fibres a b) :=
  ⟨view B (fun x => f x ^ n),(mem_core h.dom).mpr
    (stable_powers h.dom h.spatial h.square h.lap n)⟩

lemma step (n : ℕ) : generator h.dom (fibres a b) (h.mode (n+1)) =
    (((n:ℝ)+1)*(c*n+l)) • h.mode n := by
  apply Subtype.ext
  funext y
  rw [generator_apply]
  have he : extend B (h.mode (n+1)).val =ᶠ[𝓝 y.val] fun x => f x ^ (n+1) :=
    (h.dom.eventually_mem y.property).mono fun _ hx => extend_mem _ hx
  rw [lap_congr he,power_step (h.spatial.1 y y.property) (h.square y y.property) (h.lap y y.property)]
  rfl

lemma ground : generator h.dom (fibres a b) (h.mode 0) = 0 := by
  apply Subtype.ext
  funext y
  rw [generator_apply]
  have he : extend B (h.mode 0).val =ᶠ[𝓝 y.val] fun _ => 1 := by
    filter_upwards [h.dom.mem_nhds y.property] with z hz
    rw [extend_mem _ hz]
    exact pow_zero _
  rw [lap_congr he]
  change laplacian (fun _ => 1) y = 0
  simp [laplacian,coordinate]

end Ladder
end EqualMetric
end Heat.Flows
