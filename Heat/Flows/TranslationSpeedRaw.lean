module

public import Heat.Flows.TranslationLawRanks
public import Heat.Flows.UnitNormalSupport
public import Heat.Helmholtz.EnvelopeScalar

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz hiding speed
open Heat.Weighted
open Quadratic FiniteHeat
open Moving.Spatial (speed speed_analytic)
open scoped ContDiff

namespace Spatial
variable {B U : Set Point} {p x y o : Point} {ρ δ : ℝ} {a b f g : Scalar}
  {I : Set ℝ} {u : ℝ → Scalar} {k d : ℝ}

/-- The invariant coordinate is arbitrary. The first squared speed
may have critical points and its horizontal part may initially vanish. -/
structure Axial (B : Set Point) (a b : Scalar) : Prop where
  dom : IsOpen B
  first : AnalyticOnNhd ℝ a B
  second : AnalyticOnNhd ℝ b B
  regular : ∀ x ∈ B, Heat.Flows.regular a b x
  translation : ∀ x ∈ B, gradient a x 2 = 1
  fixed : ∀ x ∈ B, gradient b x 2 = 0
  leading : basicOnArcs a b B (speed a)
  mix : basicOnArcs a b B (fun x => gradient a x ⬝ᵥ gradient b x)
  drift : basicOnArcs a b B (laplacian a)
  varies : ∀ U ⊆ B, IsOpen U → ∀ x ∈ U, arcRank a b U x = 2

def square (a : Scalar) : Scalar := fun x => speed a x - 1
def logarithm (a : Scalar) : Scalar := fun x => log (square a x)/2

def Good (B : Set Point) (a : Scalar) : Prop :=
  ∀ x ∈ B, 0 < square a x ∧ gradient (logarithm a) x ≠ 0

namespace Axial
variable (H : Axial B a b)
include H

lemma chart : Snapshot.Chart B a b :=
  ⟨H.dom,fun _ hx => (H.first _ hx).contDiffAt,
    fun _ hx => (H.second _ hx).contDiffAt,H.regular⟩

lemma restrict (hs : U ⊆ B) (ho : IsOpen U) : Axial U a b := by
  have hf {g : Scalar} (ht : basicOnArcs a b B g) : basicOnArcs a b U g := by
    intro x hx y hy z hz
    have h₀ : fibre a b U x ⊆ fibre a b B x := fun _ hw => ⟨hs hw.1,hw.2⟩
    exact ht _ (hs hx) y (connectedComponentIn_mono _ h₀ hy)
      z (connectedComponentIn_mono _ h₀ hz)
  exact ⟨ho,fun _ hx => H.first _ (hs hx),fun _ hx => H.second _ (hs hx),
    fun _ hx => H.regular _ (hs hx),fun _ hx => H.translation _ (hs hx),
    fun _ hx => H.fixed _ (hs hx),hf H.leading,hf H.mix,hf H.drift,
    fun V hV => H.varies V (hV.trans hs)⟩

lemma nonzero (hx : x ∈ B) : gradient b x ≠ 0 := by
  intro hz
  apply H.regular x hx
  rw [hz,map_zero]

lemma norm (hx : x ∈ B) :
    gradient (Disk.horizontal a) x ⬝ᵥ gradient (Disk.horizontal a) x = square a x := by
  unfold Disk.horizontal square speed
  rw [grad_affine (H.first _ hx).differentiableAt ((smooth_Z x).differentiableAt (by decide)),
    one_smul,neg_one_smul,← sub_eq_add_neg,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm (gradient a x) (gradient Heat.Weighted.Z x),Disk.proj_Z,Disk.proj_Z,H.translation _ hx,z_grad]
  simp only [cons_val]
  ring

lemma nonneg (hx : x ∈ B) : 0 ≤ square a x := by
  rw [← H.norm hx]
  by_cases h : gradient (Disk.horizontal a) x = 0
  · simp [h]
  exact (dot_pos h).le

end Axial

end Spatial
end TranslationODE
end Heat.Flows
