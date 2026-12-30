module

public import Heat.Flows.Frame

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! A regular chart gives a genuine two-variable local profile for an
arcwise constant function. No global factorization is assumed. -/

variable {a b c u : Scalar} {p : Point} {B : Set Point}

def join (q : Labels) (z : ℝ) : Point := ![q 0,q 1,z]

lemma join_smooth (z : ℝ) : ContDiff ℝ 2 (fun q => join q z) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [join] <;> fun_prop

lemma join_cont : Continuous (fun w : Labels × ℝ => join w.1 w.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [join] <;> fun_prop

theorem chart_inverse (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hc : ContDiffAt ℝ 2 c p)
    (hr : gradient c p ⬝ᵥ (gradient a p ⨯₃ gradient b p) ≠ 0) :
    ∃ g : Point → Point, g (tripleMap a b c p) = p ∧ ContDiffAt ℝ 2 g (tripleMap a b c p) ∧
      (∀ᶠ x in 𝓝 p, g (tripleMap a b c x) = x) ∧
      (∀ᶠ y in 𝓝 (tripleMap a b c p), tripleMap a b c (g y) = y) := by
  obtain ⟨L,hL⟩ := triple_invertible ha hb hc hr
  have hf := triple_smooth ha hb hc
  have hd := hf.hasStrictFDerivAt hL (by decide)
  exact ⟨hf.localInverse hL (by decide),hf.localInverse_apply_image hL (by decide),
    hf.to_localInverse hL (by decide),hd.eventually_left_inverse,hd.eventually_right_inverse⟩

/-- Every noncritical fibre coordinate at the base point supplies
a section over all nearby labels and a full interval in the fibre direction. -/
theorem chart_box (ho : IsOpen B) (hp : p ∈ B)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hc : ContDiffAt ℝ 2 c p)
    (hr : gradient c p ⬝ᵥ (gradient a p ⨯₃ gradient b p) ≠ 0) :
    ∃ (g : Point → Point) (U : Set Labels) (l r : ℝ),
      g (tripleMap a b c p) = p ∧ ContDiffAt ℝ 2 g (tripleMap a b c p) ∧
      (∀ᶠ x in 𝓝 p, g (tripleMap a b c x) = x) ∧
      U ∈ 𝓝 (pair a b p) ∧ c p ∈ Ioo l r ∧
      ∀ q ∈ U, ∀ z ∈ Ioo l r, ContDiffAt ℝ 2 g (join q z) ∧
        g (join q z) ∈ B ∧ tripleMap a b c (g (join q z)) = join q z := by
  obtain ⟨g,hg,hg₂,hl,hr'⟩ := chart_inverse ha hb hc hr
  let W := {y | ContDiffAt ℝ 2 g y ∧ g y ∈ B ∧ tripleMap a b c (g y) = y}
  have hw : W ∈ 𝓝 (tripleMap a b c p) :=
    (hg₂.eventually (by decide)).and
      ((show ∀ᶠ y in 𝓝 (tripleMap a b c p), g y ∈ B from
        hg₂.continuousAt (ho.mem_nhds (by rwa [hg]))).and hr')
  have hpre : {w : Labels × ℝ | join w.1 w.2 ∈ W} ∈ 𝓝 (pair a b p,c p) :=
    join_cont.continuousAt hw
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  exact ⟨g,U,l,r,hg,hg₂,hl,hU,hlr,fun q hq z hz =>
    hUV (show (q,z) ∈ U ×ˢ V from ⟨hq,hsub hz⟩)⟩

lemma chart_pair {q : Labels} {z : ℝ} (he : tripleMap a b c p = join q z) : pair a b p = q := by
  funext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 1

/-- Nearby points can be straightened to one choice of point on each fibre,
through a path staying in the domain. -/
theorem arc_section_of_coordinate (ho : IsOpen B) (hp : p ∈ B)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hc : ContDiffAt ℝ 2 c p)
    (hr : gradient c p ⬝ᵥ (gradient a p ⨯₃ gradient b p) ≠ 0) :
    ∃ σ : Labels → Point, σ (pair a b p) = p ∧ ContDiffAt ℝ 2 σ (pair a b p) ∧
      (∀ᶠ q in 𝓝 (pair a b p), pair a b (σ q) = q) ∧
      ∀ᶠ x in 𝓝 p, σ (pair a b x) ∈ connectedComponentIn (fibre a b B x) x := by
  obtain ⟨g,U,l,r,hg,hg₂,hl,hU,hlr,H⟩ := chart_box ho hp ha hb hc hr
  let σ := fun q => g (join q (c p))
  have hs : ContDiffAt ℝ 2 σ (pair a b p) :=
    (show ContDiffAt ℝ 2 g (join (pair a b p) (c p)) from hg₂).comp (pair a b p)
      (join_smooth (c p)).contDiffAt
  refine ⟨σ,hg,hs,?_,?_⟩
  · filter_upwards [hU] with q hq
    exact chart_pair (H q hq _ hlr).2.2
  · have hpair := pair_continuous ha.continuousAt hb.continuousAt
    have hz : ∀ᶠ x : Point in 𝓝 p, c x ∈ Ioo l r :=
      hc.continuousAt (isOpen_Ioo.mem_nhds hlr)
    filter_upwards [hl,hpair hU,hz] with x hx hq hz'
    let γ (t : ℝ) := g (join (pair a b x) t)
    have hγ : ContinuousOn γ (Ioo l r) := by
      intro t ht
      have hjoin : ContinuousAt (fun u => join (pair a b x) u) t := by
        apply continuousAt_pi.mpr
        intro i
        fin_cases i <;> simp [join] <;> fun_prop
      exact ((H _ hq t ht).1.continuousAt.comp hjoin).continuousWithinAt
    have hsub : γ '' Ioo l r ⊆ fibre a b B x := by
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨_,hm,he⟩ := H _ hq t ht
      exact ⟨hm,pair_eq_iff.mp (chart_pair he)⟩
    have hx' : x ∈ γ '' Ioo l r := ⟨c x,hz',hx⟩
    exact (isPreconnected_Ioo.image γ hγ).subset_connectedComponentIn hx' hsub
      ⟨c p,hlr,rfl⟩

theorem arc_section (ho : IsOpen B) (hp : p ∈ B)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hr : regular a b p) :
    ∃ σ : Labels → Point, σ (pair a b p) = p ∧ ContDiffAt ℝ 2 σ (pair a b p) ∧
      (∀ᶠ q in 𝓝 (pair a b p), pair a b (σ q) = q) ∧
      ∀ᶠ x in 𝓝 p, σ (pair a b x) ∈ connectedComponentIn (fibre a b B x) x := by
  obtain ⟨i,hi⟩ := regular_coordinate hr
  exact arc_section_of_coordinate ho hp ha hb (by fun_prop : ContDiffAt ℝ 2 (fun x : Point => x i) p) hi

theorem local_profile (ho : IsOpen B) (hp : p ∈ B)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hr : regular a b p)
    (hu : ContDiffAt ℝ 2 u p) (h : basicOnArcs a b B u) :
    ∃ F : Labels → ℝ, ContDiffAt ℝ 2 F (pair a b p) ∧ u =ᶠ[𝓝 p] F ∘ pair a b := by
  obtain ⟨σ,he,hs,_,hm⟩ := arc_section ho hp ha hb hr
  have hc : ContDiffAt ℝ 2 u (σ (pair a b p)) := by rwa [he]
  refine ⟨u ∘ σ,hc.comp _ hs,?_⟩
  filter_upwards [ho.mem_nhds hp,hm] with x hx hσ
  exact h x hx x (mem_connectedComponentIn (self_mem_fibre hx _ _)) _ hσ


end Heat.Flows
