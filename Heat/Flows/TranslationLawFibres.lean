module

public import Heat.Flows.TranslationDiskClassification
public import Heat.Flows.LocalMotionRealizes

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

/-- A change of labels preserving the complete fibres inside a
specified domain. It then preserves arcs on every subdomain as well. -/
def Same (B : Set Point) (a b f g : Scalar) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (a x = a y ∧ b x = b y) ↔ (f x = f y ∧ g x = g y)

namespace Same

theorem refl (B : Set Point) (a b : Scalar) : Same B a b a b :=
  fun _ _ _ _ => Iff.rfl

variable (h : Same B a b f g)
include h

theorem symm : Same B f g a b := fun _ hx _ hy => (h _ hx _ hy).symm

theorem trans (h' : Same B f g r s) : Same B a b r s :=
  fun _ hx _ hy => (h _ hx _ hy).trans (h' _ hx _ hy)

theorem restrict (hs : U ⊆ B) : Same U a b f g :=
  fun _ hx _ hy => h _ (hs hx) _ (hs hy)

theorem pull (hd : R.act ⁻¹' B = D) :
    Same D (a ∘ R.act) (b ∘ R.act) (f ∘ R.act) (g ∘ R.act) :=
  fun _ hx _ hy => h _ (hd.symm.subset hx) _ (hd.symm.subset hy)

theorem pair (hx : x ∈ B) (hy : y ∈ B) : fibres a b x y ↔ fibres f g x y :=
  pair_eq_iff.trans ((h _ hx _ hy).trans pair_eq_iff.symm)

theorem levels (hs : U ⊆ B) (hx : x ∈ U) : fibre a b U x = fibre f g U x := by
  ext y
  exact ⟨fun ⟨hy,he⟩ => ⟨hy,(h _ (hs hy) _ (hs hx)).mp he⟩,
    fun ⟨hy,he⟩ => ⟨hy,(h _ (hs hy) _ (hs hx)).mpr he⟩⟩

theorem components (hs : U ⊆ B) (hx : x ∈ U) : arc a b U x = arc f g U x :=
  congrArg (fun T => connectedComponentIn T x) (h.levels hs hx)

theorem fits (he : Six.Pencil.Fits B a b E) : Six.Pencil.Fits B f g E := by
  refine ⟨?_,fun _ hx _ hy hv => (h.pair hx hy).mp (he.upper _ hx _ hy hv)⟩
  intro x hx y hy hh
  apply he.lower x hx y hy
  change y ∈ arc a b B x
  rw [h.components Subset.rfl hx]
  exact hh

end Same

end TranslationODE
end Heat.Flows
