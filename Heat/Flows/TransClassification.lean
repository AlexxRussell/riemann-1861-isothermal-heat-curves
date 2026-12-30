module

public import Heat.Flows.TransLaw

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


lemma good (h : LineChart B a b A vertical W 0) (hl : Good (a '' B) I L)
    (hm : Good (a '' B) I M) : Good B I (profile a b L M) :=
  (hl.comp h.first (mapsTo_image _ _)).add
    ((Good.static h.second).mul (hm.comp h.first (mapsTo_image _ _)))

lemma solve (h : LineChart B a b A vertical W 0) (hi : IsOpen I)
    (hl : Good (a '' B) I L) (hm : Good (a '' B) I M)
    (hh : LawOn (pair a b '' B) I A W L M) :
    ClassicalOn B I (profile a b L M) := by
  have hg := good h hl hm
  have he : CaloricOn B I (profile a b L M) := by
    intro r hr y hy
    refine ⟨(hg.spatial _ hr _ hy).contDiffAt,?_⟩
    have ha := mem_image_of_mem a hy
    rw [lap h hy (hl.spatial _ hr _ ha) (hm.spatial _ hr _ ha)]
    exact (velocity hl hm hr hy b).congr_deriv (hh r hr _ (mem_image_of_mem _ hy))
  exact he.classical h.dom hi (fun _ ht _ hx => (hg.joint _ ht _ hx).of_le (by simp))

/-- Exact reduction for any intermediate choice of identifications,
from connected components of levels to whole fibres. -/
theorem classification (h : LineChart B a b A vertical W 0) (hc : IsPreconnected B)
    (hi : IsOpen I) (he : Six.Pencil.Fits B a b E) :
    solves B E I u ↔ ∃ L M, Good (a '' B) I L ∧ Good (a '' B) I M ∧
      LawOn (pair a b '' B) I A W L M ∧ Snapshot.Agrees B I u (profile a b L M) := by
  constructor
  · intro hu
    obtain ⟨L,M,hl,hm,hh⟩ := develop h hc hi he hu
    exact ⟨L,M,hl,hm,law h hi hl hm hu.1 hh,hh⟩
  rintro ⟨L,M,hl,hm,hh,hq⟩
  refine ⟨hq.classical h.dom hi (solve h hi hl hm hh),?_⟩
  intro r hr y hy z hz e
  exact (hq r hr hy).trans
    ((congrArg (affine L M r) (he.upper y hy z hz e)).trans (hq r hr hz).symm)

theorem unique {L' M' : ℝ → ℝ → ℝ} (h : LineChart B a b A vertical W 0)
    (hc : IsPreconnected B) (he : Snapshot.Agrees B I (profile a b L M) (profile a b L' M')) :
    ∀ t ∈ I, ∀ s ∈ a '' B, L t s = L' t s ∧ M t s = M' t s := by
  intro t ht
  rw [← fst_image a b]
  apply separate (image h hc).1
  rintro _ ⟨y,hy,rfl⟩
  exact he t ht hy

end Transnormal
end Heat.Flows
