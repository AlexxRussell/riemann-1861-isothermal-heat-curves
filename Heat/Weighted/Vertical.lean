module

public import Heat.Weighted.Geometry
public import Heat.Flows.Relations

@[expose] public section

/-! Vertical lines give sections of s. An intermediate value argument
rules out even a continuous real label determining both H and s. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


def vertical (p : Point) (z : ℝ) : Point := ![p 0,p 1,z-r p]

@[simp] lemma vertical_self (p : Point) : vertical p (s p) = p := by
  funext i
  fin_cases i <;> simp [vertical,s]

@[simp] lemma H_vertical (p : Point) (z : ℝ) : H (vertical p z) = H p := rfl

@[simp] lemma s_vertical (p : Point) (z : ℝ) : s (vertical p z) = z := by
  change r p + (z-r p) = z
  ring

lemma vertical_smooth (p : Point) : ContDiff ℝ 2 (vertical p) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [vertical] <;> fun_prop

lemma vertical_cont : Continuous (fun x : Point × ℝ => vertical x.1 x.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [vertical,r] <;> fun_prop

variable {B : Set Point} {p : Point}

lemma near_vertical (ho : IsOpen B) (hp : p ∈ B) :
    ∀ᶠ z in 𝓝 (s p), vertical p z ∈ B :=
  (vertical_smooth p).continuous.continuousAt (ho.mem_nhds (by simpa))

lemma vertical_tube (ho : IsOpen B) (hp : p ∈ B) :
    ∃ a b, a < b ∧ ∀ᶠ q in 𝓝 p, MapsTo (vertical q) (Icc a b) B := by
  have h : (fun x : Point × ℝ => vertical x.1 x.2) ⁻¹' B ∈ 𝓝 (p,s p) :=
    vertical_cont.continuousAt (ho.mem_nhds (by simpa))
  rw [nhds_prod_eq,Filter.mem_prod_iff] at h
  obtain ⟨U,hU,V,hV,hUV⟩ := h
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨b,hb,hub⟩ := exists_between hu
  refine ⟨s p,b,hb,?_⟩
  filter_upwards [hU] with q hq
  exact fun z hz => hUV (show (q,z) ∈ U ×ˢ V from
    ⟨hq,hlu ⟨hl.trans_le hz.1,hz.2.trans_lt hub⟩⟩)

lemma between_nearby {f g : Scalar} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (hne : f p ≠ g p) :
    ∃ m : ℝ, ∀ᶠ x in 𝓝 p, m ∈ Icc (f x) (g x) ∨ m ∈ Icc (g x) (f x) := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨m,ha,hb⟩ := exists_between h
    refine ⟨m,?_⟩
    filter_upwards [hf (gt_mem_nhds ha),hg (lt_mem_nhds hb)] with x hx hy
    exact Or.inl ⟨le_of_lt hx,le_of_lt hy⟩
  · obtain ⟨m,ha,hb⟩ := exists_between h
    refine ⟨m,?_⟩
    filter_upwards [hg (gt_mem_nhds ha),hf (lt_mem_nhds hb)] with x hx hy
    exact Or.inr ⟨le_of_lt hx,le_of_lt hy⟩

theorem no_single_label (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    {β : Scalar} (hβ : ContinuousOn β B)
    (h : ∀ x ∈ B, ∀ y ∈ B, β x = β y → H x = H y ∧ s x = s y) : False := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨a,b,hab,ht⟩ := vertical_tube ho hp
  have hc (z : ℝ) (hz : z ∈ Icc a b) :
      ContinuousAt (fun x => β (vertical x z)) p := by
    have hc : ContinuousAt (fun x => vertical x z) p :=
      (vertical_cont.comp (continuous_id.prodMk (continuous_const (y := z)))).continuousAt
    exact (hβ.continuousAt (ho.mem_nhds (ht.self_of_nhds hz))).comp (f := fun x => vertical x z) hc
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hne : β (vertical p a) ≠ β (vertical p b) := by
    intro e
    have he := (h _ (ht.self_of_nhds ha) _ (ht.self_of_nhds hb) e).2
    exact hab.ne (by simpa using he)
  obtain ⟨m,hm⟩ := between_nearby (hc _ ha) (hc _ hb) hne
  have hr : ∀ᶠ q in 𝓝 p, ∃ x ∈ B, H x = H q ∧ β x = m := by
    filter_upwards [ht,hm] with q hq he
    have hcont := hβ.comp (vertical_smooth q).continuous.continuousOn hq
    have hi : m ∈ (β ∘ vertical q) '' Icc a b :=
      he.elim (fun h' => intermediate_value_Icc hab.le hcont h')
        (fun h' => intermediate_value_Icc' hab.le hcont h')
    obtain ⟨z,hz,heq⟩ := hi
    exact ⟨_,hq hz,rfl,heq⟩
  have hf : H =ᶠ[𝓝 p] (fun _ => H p) := by
    obtain ⟨x,hx,hxp,hxm⟩ := hr.self_of_nhds
    filter_upwards [hr] with q hq
    obtain ⟨y,hy,hyq,hym⟩ := hq
    exact hyq.symm.trans ((h _ hy _ hx (hym.trans hxm.symm)).1.trans hxp)
  have hz : gradient H p = 0 := by
    rw [grad_congr hf]
    funext i
    simp [gradient,coordinate]
  apply regular_Hs (hB hp)
  rw [hz,map_zero,LinearMap.zero_apply]

end Heat.Weighted
