module

public import Heat.Flows.TranslationLawMotion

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

namespace Transport

/-- Transport the subspace of actual heat fields, including the
identification of arbitrary off-domain extensions. -/
theorem dimension {n : ℕ} (ho : IsOpen B) (hi : IsOpen I)
    (hd : R.act ⁻¹' B = D) (h : Dimension D I (solves D (R.relation E) I) n) :
    Dimension B I (solves B E I) n := by
  obtain ⟨W,hW,hr,he⟩ := h
  let L := (restrict R hd I).comp W.subtype
  have hf : Function.Injective L := (injective hd I).comp Subtype.val_injective
  refine ⟨LinearMap.range L,inferInstance,(LinearMap.finrank_range_of_inj hf).trans hr,?_⟩
  intro u
  rw [R.solves_iff ho hi hd,he]
  constructor
  · intro hu
    exact ⟨⟨_,hu⟩,identity hd I u⟩
  rintro ⟨v,hv⟩
  have hm := injective hd I (show restrict R hd I v.val =
      restrict R hd I (onDomain D I (fun t => u t ∘ R.act)) from
    hv.trans (identity hd I u).symm)
  exact hm ▸ v.property

end Transport

end TranslationODE
end Heat.Flows
