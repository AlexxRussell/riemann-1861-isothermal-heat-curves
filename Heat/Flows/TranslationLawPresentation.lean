module

public import Heat.Flows.TranslationLawDimension
public import Heat.Flows.ConformalComplete
public import Heat.Flows.HelixComplete

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.RadialModes
open Quadratic Bivariate FiniteHeat
open scoped ContDiff

variable {B U D : Set Point} {p x y : Point} {ρ : ℝ} {a b f g r s : Scalar}
  {I : Set ℝ} {u v : ℝ → Scalar} {E : Point → Point → Prop} {R : Motion}

variable {P : Model} {k d l : ℝ} {ζ F : ℂ → ℂ} {C : ℂ}

/-- The solution formula in the original spatial coordinates. -/
def field (R : Motion) (P : Model) (f g : Scalar) (w : Coeff 4) (t : ℝ) :=
  solution P f g w t ∘ R.rev.act

structure Presentation (B : Set Point) (a b : Scalar) (R : Motion) (P : Model)
    (f g : Scalar) : Prop where
  chart : Chart P (R.act ⁻¹' B) f g
  same : Same (R.act ⁻¹' B) (a ∘ R.act) (b ∘ R.act) f g

/-- This includes uniqueness, existence for every coefficient vector,
and the dimension statement for actual fields on the open domain. -/
def Complete (B : Set Point) (a b : Scalar) (G : Coeff 4 → ℝ → Scalar) : Prop :=
  ∀ I : Set ℝ, IsOpen I → IsConnected I → ∀ E, Six.Pencil.Fits B a b E →
    Dimension B I (solves B E I) 4 ∧
      (∀ w, solves B E I (G w)) ∧
      ∀ u, solves B E I u ↔ ∃! w, Snapshot.Agrees B I u (G w)

namespace Presentation
variable (H : Presentation B a b R P f g)
include H

omit H in
lemma connected (R : Motion) (hc : IsConnected B) : IsConnected (R.act ⁻¹' B) := by
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨⟨R.rev.act x,?_⟩,R.preconnected hc.isPreconnected⟩
  rw [mem_preimage,R.act_rev]
  exact hx

theorem complete (ho : IsOpen B) (hc : IsConnected B) :
    Complete B a b (field R P f g) := by
  intro I hi hj E he
  have hD := connected R hc
  have hr : Six.Pencil.Fits (R.act ⁻¹' B) f g (R.relation E) :=
    H.same.fits (R.fits rfl he)
  refine ⟨Transport.dimension ho hi rfl (dimension H.chart hD hr hi hj),
    fun w => R.back ho hi rfl (solves_all H.chart hD hr hi w),?_⟩
  intro u
  rw [R.solves_iff ho hi rfl,Transnormal.Translation.classification H.chart hD hr hi hj]
  have heq : (fun w => Snapshot.Agrees (R.act ⁻¹' B) I
      (fun t => u t ∘ R.act) (solution P f g w)) =
      (fun w => Snapshot.Agrees B I u (field R P f g w)) :=
    funext fun _ => propext (Transport.agrees (R := R) rfl)
  exact iff_of_eq (congrArg ExistsUnique heq)

theorem realizes (hc : Snapshot.Chart B a b)
    (hv : Realizes (R.act ⁻¹' B) f g v) : Realizes B a b (fun t => v t ∘ R.rev.act) :=
  R.restores rfl (H.same.symm.realizes (R.chart hc) hv)

end Presentation

end TranslationODE
end Heat.Flows
