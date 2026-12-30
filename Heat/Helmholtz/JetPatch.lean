module

public import Heat.Helmholtz.JetCell

@[expose] public section

/-! Compactness chooses a persistent analytic branch on some open subregion. The union argument only requires a local graph at each root. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {z : Y}
  {V W U : Set X} {K J : Set Y} {T : X → Y → Prop} {P : (X → Y) → X → Prop}

def Avoid (x : X) (T : X → Y → Prop) (K : Set Y) :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ U →
    ∃ W, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ ∀ y ∈ W, ∀ z ∈ K, ¬ T y z

omit [TopologicalSpace Y] in
lemma Avoid.mono (h : Avoid x T K) (hs : J ⊆ K) : Avoid x T J := by
  obtain ⟨U,hu,hx,h⟩ := h
  refine ⟨U,hu,hx,fun V hv hn hs' => ?_⟩
  obtain ⟨W,hw,hm,he,ht⟩ := h V hv hn hs'
  exact ⟨W,hw,hm,he,fun y hy z hz => ht y hy z (hs hz)⟩

omit [TopologicalSpace Y] in
lemma Avoid.union (h : Avoid x T K) (k : Avoid x T J) : Avoid x T (K ∪ J) := by
  obtain ⟨U,hu,hx,h⟩ := h
  obtain ⟨U',hu',hx',k⟩ := k
  refine ⟨U ∩ U',hu.inter hu',⟨hx,hx'⟩,?_⟩
  intro V hv hn hs
  obtain ⟨W,hw,hm,he,ht⟩ := h V hv hn (hs.trans inter_subset_left)
  obtain ⟨W',hw',hm',he',ht'⟩ := k W hw hm (he.trans (hs.trans inter_subset_right))
  refine ⟨W',hw',hm',he'.trans he,?_⟩
  rintro y hy z (hz|hz)
  · exact ht y (he' hy) z hz
  exact ht' y hy z hz

lemma Avoid.compact (hk : IsCompact K)
    (h : ∀ z ∈ K, ∃ J ∈ 𝓝 z, Avoid x T J) : Avoid x T K := by
  refine IsCompact.induction_on hk (p := Avoid x T) ?_ ?_ ?_ ?_
  · exact ⟨univ,isOpen_univ,mem_univ _,fun V hv hn _ => ⟨V,hv,hn,Subset.rfl,by simp⟩⟩
  · exact fun _ _ hs hh => hh.mono hs
  · exact fun _ _ hh h' => hh.union h'
  intro z hz
  obtain ⟨J,hj,he⟩ := h z hz
  exact ⟨J,mem_nhdsWithin_of_mem_nhds hj,he⟩

omit [TopologicalSpace Y] in
lemma Avoid.excludes (h : Avoid x T K) (hu : IsOpen U) (hx : x ∈ U)
    (ha : ∀ y ∈ U, ∃ z ∈ K, T y z) : False := by
  obtain ⟨V,hv,hy,h⟩ := h
  obtain ⟨W,_,⟨y,hy⟩,hw,hz⟩ := h (V ∩ U) (hv.inter hu)
    ⟨x,hy,hx⟩ inter_subset_left
  obtain ⟨z,hm,ht⟩ := ha y (hw hy).2
  exact hz y hy z hm ht

def Branch (T : X → Y → Prop) (P : (X → Y) → X → Prop) (U : Set X) :=
  ∃ W, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ ∃ g : X → Y, ∀ y ∈ W, P g y ∧ T y (g y)

lemma rectangle {R : X × Y → Prop} (h : ∀ᶠ t in 𝓝 (x,z), R t) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ J ∈ 𝓝 z, ∀ y ∈ V, ∀ w ∈ J, R (y,w) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U,hu,J,hj,he⟩ := mem_prod_iff.mp h
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp hu
  exact ⟨V,ho,hx,J,hj,fun y hy w hw => he (show (y,w) ∈ U ×ˢ J from ⟨hv hy,hw⟩)⟩

lemma persistent (hk : IsCompact K) (hu : IsOpen U) (hx : x ∈ U)
    (ha : ∀ y ∈ U, ∃ z ∈ K, T y z)
    (hc : ∀ y ∈ U, ∀ z, ¬ T y z → ∀ᶠ t in 𝓝 (y,z), ¬ T t.1 t.2)
    (hr : ∀ z ∈ K, T x z → ∃ g : X → Y,
      (∀ᶠ y in 𝓝 x, P g y ∧ ContinuousAt g y) ∧
      ∀ᶠ t in 𝓝 (x,z), T t.1 t.2 → t.2 = g t.1) : Branch T P U := by
  by_contra hn
  apply Avoid.excludes _ hu hx ha
  apply Avoid.compact hk
  intro z hz
  by_cases ht : T x z
  · obtain ⟨g,hg,he⟩ := hr z hz ht
    obtain ⟨V,hv,hx',J,hj,he⟩ := rectangle he
    obtain ⟨W,hw,ho,hy⟩ := mem_nhds_iff.mp hg
    refine ⟨J,hj,V ∩ W ∩ U,(hv.inter ho).inter hu,⟨⟨hx',hy⟩,hx⟩,?_⟩
    intro D hd hD hs
    obtain ⟨y,hy,ht⟩ : ∃ y ∈ D, ¬ T y (g y) := by
      by_contra! H
      exact hn ⟨D,hd,hD,hs.trans inter_subset_right,g,
        fun y hy => ⟨(hw (hs hy).1.2).1,H y hy⟩⟩
    have hh : ∀ᶠ t in 𝓝 y, ¬ T t (g t) :=
      (continuousAt_id.prodMk_nhds (hw (hs hy).1.2).2).eventually (hc y (hs hy).2 _ ht)
    obtain ⟨E,hE,hE',hy'⟩ := mem_nhds_iff.mp hh
    refine ⟨D ∩ E,hd.inter hE',⟨y,hy,hy'⟩,inter_subset_left,?_⟩
    intro t ht w hW hh
    exact hE ht.2 ((he t (hs ht.1).1.1 w hW hh) ▸ hh)
  obtain ⟨V,hv,hx',J,hj,he⟩ := rectangle (hc x hx z ht)
  exact ⟨J,hj,V,hv,hx',fun D hd hD hs => ⟨D,hd,hD,Subset.rfl,fun y hy => he y (hs hy)⟩⟩

lemma compact_avoids (hk : IsCompact K) (h : ∀ z ∈ K, ∀ᶠ t in 𝓝 (x,z), ¬ T t.1 t.2) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, ¬ T y z := by
  refine IsCompact.induction_on hk (p := fun J => ∀ᶠ y in 𝓝 x, ∀ z ∈ J, ¬ T y z) ?_ ?_ ?_ ?_
  · simp
  · intro S V hs he
    exact he.mono fun _ hy z hz => hy z (hs hz)
  · intro S V hs hv
    filter_upwards [hs,hv] with y hy hy'
    rintro z (hz|hz)
    · exact hy z hz
    exact hy' z hz
  intro z hz
  obtain ⟨V,hv,hx,J,hj,he⟩ := rectangle (h z hz)
  exact ⟨J,mem_nhdsWithin_of_mem_nhds hj,(hv.eventually_mem hx).mono he⟩

end Heat.Helmholtz.ScalarJet
