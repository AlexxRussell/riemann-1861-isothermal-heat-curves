module

public import Heat.Flows.Relabel
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Polynomial-in-time heat witnesses from a length-three Laplacian
chain. Spanning is tested on every nonempty open set of times. -/

namespace Quadratic

def basicOnFibres (f g : Scalar) (B : Set Point) (a : Scalar) :=
  ∀ x ∈ B, ∀ y ∈ B, pair f g x = pair f g y → a x = a y

def Witness (f g : Scalar) (B : Set Point) (u : ℝ → Scalar) : Prop :=
  Caloric u ∧ ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t, basicOnFibres f g B (u t)) ∧
  ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ p ∈ B, Spanning u I p

def Realized (f g : Scalar) (B : Set Point) := ∃ u, Witness f g B u

variable {f g a b : Scalar} {p : Point} {r s c : ℝ} {B : Set Point} {I : Set ℝ}

theorem curve_span {u : ℝ → Scalar} (ho : IsOpen I) (hn : I.Nonempty)
    (he : ∀ t, gradient (u t) p = gradient a p + t • gradient b p) :
    Spanning u I p ↔ regular a b p := by
  obtain ⟨t,ht⟩ := hn
  obtain ⟨l,r,hlr,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  obtain ⟨s,hs,hs'⟩ := exists_between hlr.2
  have hsI := h (show s ∈ Ioo l r from ⟨hlr.1.trans hs,hs'⟩)
  let W := Submodule.span ℝ ((fun t => gradient (u t) p) '' I)
  have hm (t) (ht : t ∈ I) : gradient a p + t • gradient b p ∈ W := by
    rw [← he]
    exact Submodule.subset_span (mem_image_of_mem _ ht)
  have hb : gradient b p ∈ W := by
    have hh := W.smul_mem (s-t)⁻¹ (W.sub_mem (hm s hsI) (hm t ht))
    rwa [add_sub_add_left_eq_sub,←sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hs.ne')] at hh
  have ha : gradient a p ∈ W := by
    have hh := W.sub_mem (hm t ht) (W.smul_mem t hb)
    rwa [add_sub_cancel_right] at hh
  have hh : W = Submodule.span ℝ {gradient a p,gradient b p} := by
    apply le_antisymm
    · unfold W
      rw [Submodule.span_le]
      rintro _ ⟨t,_,rfl⟩
      dsimp only
      rw [he]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro x (rfl|h')
      · exact ha
      · exact (mem_singleton_iff.mp h').symm ▸ hb
  change Module.finrank ℝ W = 2 ↔ _
  rw [hh]
  constructor
  · intro hdim
    apply crossProduct_ne_zero_iff_linearIndependent.mpr
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Matrix.range_cons_cons_empty,Fintype.card_fin,Set.finrank,hdim]
  · exact rank_of_regular

def heatPoly (a b : Scalar) (c : ℝ) (t : ℝ) (x : Point) := 1*a x + t*b x + c*t^2

theorem heatPoly_witness (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hab : ∀ p, laplacian a p = b p) (hbc : ∀ p, laplacian b p = 2*c)
    (h₁ : basicOnFibres f g B a) (h₂ : basicOnFibres f g B b)
    (hr : ∀ p ∈ B, regular a b p) : Witness f g B (heatPoly a b c) := by
  refine ⟨⟨fun t => ?_,fun t p => ?_⟩,?_,fun t x hx y hy he => ?_,fun I ho hn p hp => ?_⟩
  · exact ((contDiff_const.mul ha).add (contDiff_const.mul hb)).add contDiff_const
  · unfold heatPoly
    rw [lap_affine ha.contDiffAt hb.contDiffAt,hab,hbc]
    compute_derivative
  · exact ((contDiff_const.mul (ha.comp contDiff_snd)).add
      (contDiff_fst.mul (hb.comp contDiff_snd))).add
        (contDiff_const.mul (contDiff_fst.pow 2))
  · rw [heatPoly,heatPoly,h₁ _ hx _ hy he,h₂ _ hx _ hy he]
  apply (curve_span (a := a) (b := b) ho hn _).mpr (hr p hp)
  intro t
  unfold heatPoly
  rw [grad_affine (ha.differentiable (by decide) p) (hb.differentiable (by decide) p),one_smul]


lemma basic_combination {h : ℝ → ℝ → ℝ} :
    basicOnFibres f g B (fun x => h (f x) (g x)) := by
  intro p _ q _ he
  obtain ⟨he₁,he₂⟩ := pair_eq_iff.mp he
  simp only [he₁,he₂]

theorem chain_witness (hf : OfDegreeTwo f r) (hg : OfDegreeTwo g s)
    (hr : ∀ p ∈ B, regular f g p)
    (ha : ContDiff ℝ 2 a) (h₁ : basicOnFibres f g B a)
    {u v k : ℝ}
    (hl : ∀ p, laplacian a p = u * f p + v * g p + k)
    (hd : ∀ p ∈ B, ∃ x y : ℝ, gradient a p = x • gradient f p + y • gradient g p ∧
      x * v - y * u ≠ 0) : Realized f g B := by
  let b := fun p => u * f p + v * g p + k
  have hb : ContDiff ℝ 2 b :=
    ((contDiff_const.mul hf.smooth).add (contDiff_const.mul hg.smooth)).add contDiff_const
  refine ⟨_,heatPoly_witness (b := b) (c := (u*r+v*s)/2) ha hb hl ?_ h₁ ?_ ?_⟩
  · intro p
    unfold b
    rw [lap_affine hf.smooth.contDiffAt hg.smooth.contDiffAt,hf.lap,hg.lap]
    ring
  · exact basic_combination (h := fun x y => u*x+v*y+k)
  · intro p hp
    obtain ⟨x,y,hx,hy⟩ := hd p hp
    have he := grad_affine (hf.smooth.differentiable (by decide) p)
      (hg.smooth.differentiable (by decide) p) u v k
    exact (regular_transform hx he).mpr ⟨hy,hr _ hp⟩

end Quadratic
end Heat.Flows
