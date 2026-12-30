module

public import Heat.Flows.FieldGenerator
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

open scoped QuotientGroup

variable {P : ℝ[X]}

theorem constant_range (hc : IsPreconnected B) (hj : IsPreconnected I)
    (hP : ∀ x ∈ B, Fixed.annihilates B E I x P)
    (f : LinearMap.range (aeval (D ho hi E) P))
    (r s : I) (x y : B) : f.val.val r x = f.val.val s y := by
  obtain ⟨f,g,he⟩ := f
  obtain ⟨u,hu,rfl⟩ := represent g
  subst f
  change (aeval (D ho hi E) P (asField ho hi hu)).val r x =
    (aeval (D ho hi E) P (asField ho hi hu)).val s y
  rw [D_aeval]
  exact Fixed.forcing ho hc y.property hi hj s.property hu hP _ r.property _ x.property

def atPoint (r : I) (x : B) (L : Module.End ℝ (space ho hi E)) : LinearMap.range L →ₗ[ℝ] ℝ where
  toFun f := f.val.val r x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem codimension (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I)
    (hP : ∀ x ∈ B, Fixed.annihilates B E I x P) :
    FiniteDimensional ℝ (↥(space ho hi E) ⧸ LinearMap.ker (aeval (D ho hi E) P)) ∧
    Module.finrank ℝ (↥(space ho hi E) ⧸ LinearMap.ker (aeval (D ho hi E) P)) ≤ 1 := by
  let L := aeval (D ho hi E) P
  let e := atPoint ⟨t,ht⟩ ⟨p,hp⟩ L
  have he : Function.Injective e := by
    intro f g hfg
    apply Subtype.ext
    apply Subtype.ext
    funext r x
    exact (constant_range hc hj hP f r ⟨t,ht⟩ x ⟨p,hp⟩).trans
      (hfg.trans (constant_range hc hj hP g _ r _ x))
  let A := e.comp L.quotKerEquivRange.toLinearMap
  have ha : Function.Injective A := he.comp L.quotKerEquivRange.injective
  exact ⟨FiniteDimensional.of_injective A ha,by
    simpa using LinearMap.finrank_le_finrank_of_injective ha⟩

theorem kernel_iff (hu : solves B E I u) :
    asField ho hi hu ∈ LinearMap.ker (aeval (D ho hi E) P) ↔
      ∀ t ∈ I, ∀ x ∈ B, (∑ j ∈ Finset.range (P.natDegree+1),
        P.coeff j * iteratedDeriv j (fun s => u s x) t) = 0 := by
  rw [LinearMap.mem_ker,←Subtype.val_inj,D_aeval]
  constructor
  · intro h t ht x hx
    rw [Fixed.response_time ho hi hu P ht hx]
    exact congrFun (congrFun h ⟨t,ht⟩) ⟨x,hx⟩
  intro h
  funext t x
  exact (Fixed.response_time ho hi hu P t.property x.property).symm.trans
    (h _ t.property _ x.property)

end Fields
end Heat.Flows
