module

public import Heat.Flows.TranslationLawTransfer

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

def restrict (R : Motion) (hd : R.act ⁻¹' B = D) (I : Set ℝ) :
    (I → D → ℝ) →ₗ[ℝ] (I → B → ℝ) where
  toFun z := fun t x => z t ⟨R.rev.act x,(R.inverse_image hd).symm.subset x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma injective (hd : R.act ⁻¹' B = D) (I : Set ℝ) :
    Function.Injective (restrict R hd I) := by
  intro f g h
  funext t x
  let y : B := ⟨R.act x,hd.symm.subset x.property⟩
  let z : D := ⟨R.rev.act y,(R.inverse_image hd).symm.subset y.property⟩
  have he : z = x := Subtype.ext (R.rev_act _)
  have hv : f t z = g t z := congrFun (congrFun h t) y
  exact he ▸ hv

lemma identity (hd : R.act ⁻¹' B = D) (I : Set ℝ) (u : ℝ → Scalar) :
    restrict R hd I (onDomain D I (fun t => u t ∘ R.act)) = onDomain B I u := by
  funext t x
  change u t (R.act (R.rev.act x)) = u t x
  rw [R.act_rev]

lemma agrees (hd : R.act ⁻¹' B = D) :
    Snapshot.Agrees D I (fun t => u t ∘ R.act) v ↔
      Snapshot.Agrees B I u (fun t => v t ∘ R.rev.act) := by
  constructor
  · intro h t ht x hx
    have hh := h t ht ((R.inverse_image hd).symm.subset hx)
    change u t (R.act (R.rev.act x)) = v t (R.rev.act x) at hh
    rw [R.act_rev] at hh
    exact hh
  intro h t ht x hx
  have hh := h t ht (hd.symm.subset hx)
  change u t (R.act x) = v t (R.rev.act (R.act x)) at hh
  rw [R.rev_act] at hh
  exact hh

end Transport

end TranslationODE
end Heat.Flows
