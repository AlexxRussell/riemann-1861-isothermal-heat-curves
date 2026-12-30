module

public import Heat.Flows.FieldIdentify

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


variable {S : PolyMatrix} {W : GermTable p}


open scoped ContDiff
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E}



open Frobenius
variable {d : P} {J K : Segment}


variable {e : Residue d ≃ₗ[ℝ] E}

lemma identify_point (he : ∀ x, e ((Polynomial.X : P) • x) = Z (e x))
    (r : PolyRow) (p : Labels) (w : Data E) :
    e (identify e w (point r p)) = observe Z r p w := by
  rw [identify_value,map_sum,observe_apply]
  apply Finset.sum_congr rfl
  intro i _
  change e.toLinearMap ((r i p) • e.symm (w i)) = _
  rw [intertwine (f := e.toLinearMap) he,LinearEquiv.coe_toLinearMap,e.apply_symm_apply]

lemma null_words (R : Rows) (p : Labels) (l : Vec →ₗ[P] Residue d) :
    l ∈ Null (spanAt R p) d ↔ ∀ w, l (R p w) = 0 := by
  constructor
  · exact fun h w => h _ (Submodule.subset_span (Set.mem_range_self w))
  intro h
  change spanAt R p ≤ LinearMap.ker l
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact h w

lemma identify_admissible (he : ∀ x, e ((Polynomial.X : P) • x) = Z (e x))
    (T S : PolyMatrix) (p : Labels) :
    (admissible (readings Z T S) p).map (identify e).toLinearMap =
      Null (spanAt (rowField T S) p) d := by
  ext l
  obtain ⟨w,rfl⟩ := (identify e).surjective l
  rw [null_words]
  have hi (i : Words) : readings Z T S i p w = 0 ↔ identify e w (rowField T S p i) = 0 := by
    change observe Z (extend T S i) p w = 0 ↔ identify e w (point (extend T S i) p) = 0
    rw [← identify_point he,e.map_eq_zero_iff]
  constructor
  · rintro ⟨u,hu,heq⟩
    have hu' : u = w := (identify e).injective heq
    subst u
    exact fun i => (hi i).mp (hu i)
  exact fun h => ⟨w,fun i => (hi i).mpr (h i),rfl⟩

end Field
end Spectral
end Heat.Flows
