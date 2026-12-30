module

public import Heat.Weighted.Static

@[expose] public section

/-! Classification of all basic classical heat flows on balls.
Two equal-s points with different H recover the additive constant.
Their evolution shows that this constant cannot depend on time. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


def BasicFlow (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) : Prop :=
  CaloricOn B I u ∧ ∀ t ∈ I, basicOnArcs H Q B (u t)

def FlowForm (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) (c : ℝ) (F : Profile) : Prop :=
  OneDim F (s '' B) I ∧ ∀ t ∈ I, ∀ x ∈ B, u t x = heat F c t x

variable {B : Set Point} {p x y : Point} {I : Set ℝ} {u v : ℝ → Scalar}
    {f : ℝ → ℝ} {F G : Profile} {R c d : ℝ}

lemma distinct_heights (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper) :
    ∃ x ∈ B, ∃ y ∈ B, s x = s y ∧ H x ≠ H y := by
  by_contra! h
  exact no_single_label ho hn hB (β := s)
    (fun x hx => (smooth_s (hB hx)).continuousAt.continuousWithinAt)
    (fun x hx y hy he => ⟨h _ hx _ hy he,he⟩)

lemma recover_constant {g : Scalar} (hx : x ∈ B) (hy : y ∈ B) (he : s x = s y)
    (h : ∀ z ∈ B, g z = H z * f (s z) + c) :
    g y * H x - g x * H y = c * (H x - H y) := by
  rw [h _ hx,h _ hy,he]
  ring

lemma constant_time (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hi : IsOpen I) (hc : IsPreconnected I) (hi' : I.Nonempty)
    (hu : CaloricOn B I u) {a : ℝ → ℝ}
    (ha : ∀ t ∈ I, SliceForm B (u t) (a t) (F t)) :
    ∃ c, ∀ t ∈ I, a t = c := by
  obtain ⟨x,hx,y,hy,he,hne⟩ := distinct_heights ho hn hB
  obtain ⟨t₀,ht₀⟩ := hi'
  let g := fun t => u t y * H x - u t x * H y
  have hd (t) (ht : t ∈ I) : HasDerivAt g 0 t := by
    refine (((hu t ht y hy).2.mul_const (H x)).fun_sub
      ((hu t ht x hx).2.mul_const (H y))).congr_deriv ?_
    rw [(ha _ ht).lap ho hB hy,(ha _ ht).lap ho hB hx,he]
    ring
  refine ⟨a t₀,fun t ht => ?_⟩
  have hr := constant_on_interval hi hc hd t ht t₀ ht₀
  unfold g at hr
  rw [recover_constant hx hy he (ha _ ht).2,
    recover_constant hx hy he (ha _ ht₀).2] at hr
  exact mul_right_cancel₀ (sub_ne_zero.mpr hne) hr

lemma caloric_congr (ho : IsOpen B) (hi : IsOpen I) (hu : CaloricOn B I u)
    (he : ∀ t ∈ I, ∀ x ∈ B, v t x = u t x) : CaloricOn B I v := by
  intro t ht x hx
  have hs : v t =ᶠ[𝓝 x] u t :=
    Filter.eventually_of_mem (ho.mem_nhds hx) (he t ht)
  refine ⟨(hu t ht x hx).1.congr_of_eventuallyEq hs,?_⟩
  rw [lap_congr hs]
  apply (hu t ht x hx).2.congr_of_eventuallyEq
  filter_upwards [hi.mem_nhds ht] with τ hτ
  exact he τ hτ x hx

theorem flow_descent (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hc : IsPreconnected B) (hl : ∀ z, IsPreconnected (level B z))
    (hi : IsOpen I) (hI : IsPreconnected I) (hi' : I.Nonempty)
    (hu : BasicFlow B I u) : ∃ c F, FlowForm B I u c F := by
  have hs (t) (ht : t ∈ I) := slice_descent ho hB hc hn hl (u := u t)
    ⟨fun x hx => (hu.1 _ ht x hx).1,hu.2 _ ht,lap_basic hi hu.1 hu.2 ht⟩
  choose! a F h using hs
  obtain ⟨c,ha⟩ := constant_time ho hn hB hi hI hi' hu.1 h
  have he (t) (ht : t ∈ I) (x) (hx : x ∈ B) : u t x = heat F c t x := by
    rw [heat,(h _ ht).2 _ hx,ha _ ht]
  have hf : RegularProfile F (s '' B) I := fun _ ht => (h _ ht).1
  exact ⟨c,F,(caloric_iff hB hf).mp (caloric_congr ho hi hu.1
    (fun _ ht _ hx => (he _ ht _ hx).symm)),he⟩

theorem FlowForm.basic (ho : IsOpen B) (hB : B ⊆ upper) (hi : IsOpen I)
    (h : FlowForm B I u c F) : BasicFlow B I u := by
  refine ⟨caloric_congr ho hi (caloric hB h.1 c) h.2,?_⟩
  intro t ht
  exact (SliceForm.basic ho hB (u := u t) (f := F t) (c := c)
    ⟨h.1.1 t ht,h.2 t ht⟩).2.1

lemma FlowForm.spans (ho : IsOpen B) (hB : B ⊆ upper) (h : FlowForm B I u c F)
    (hx : x ∈ B) : Spanning u I x ↔ JetSpans F I (s x) := by
  have he : (fun t => gradient (u t) x) '' I =
      (fun t => gradient (heat F c t) x) '' I := by
    apply Set.EqOn.image_eq
    intro t ht
    exact grad_congr (Filter.eventually_of_mem (ho.mem_nhds hx) (h.2 t ht))
  rw [← spanning_iff (c := c) (hB hx) (fun _ ht => h.1.1 _ ht _ (mem_image_of_mem s hx))]
  exact iff_of_eq (congrArg (fun S : Set Point => Module.finrank ℝ (Submodule.span ℝ S) = 2) he)

theorem FlowForm.unique (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hi : I.Nonempty) (h : FlowForm B I u c F) (h' : FlowForm B I u d G) :
    c = d ∧ ∀ t ∈ I, EqOn (F t) (G t) (s '' B) := by
  obtain ⟨x,hx,y,hy,he,hne⟩ := distinct_heights ho hn hB
  obtain ⟨t₀,ht₀⟩ := hi
  have hc : c = d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [← recover_constant (f := F t₀) hx hy he (h.2 t₀ ht₀),
        ← recover_constant (f := G t₀) hx hy he (h'.2 t₀ ht₀)]
  refine ⟨hc,?_⟩
  rintro t ht _ ⟨p,hp,rfl⟩
  have h₀ := (h.2 t ht p hp).symm.trans (h'.2 t ht p hp)
  unfold heat at h₀
  rw [hc] at h₀
  exact mul_left_cancel₀ (H_pos (hB hp)).ne' (add_right_cancel h₀)

theorem flow_classification (hr : 0 < R) (hp : R ≤ p 1)
    (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    BasicFlow (ball p R) I u ↔ ∃ c F, FlowForm (ball p R) I u c F :=
  ⟨flow_descent (open_ball p R) ⟨p,mem_ball hr⟩ (ball_in_upper hp)
    (preconnected_ball p R) (level_preconnected hp) hi hc hn,
    fun ⟨_,_,h⟩ => h.basic (open_ball p R) (ball_in_upper hp) hi⟩

theorem spanning_classification (hr : 0 < R) (hp : R ≤ p 1)
    (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    (BasicFlow (ball p R) I u ∧ ∀ x ∈ ball p R, Spanning u I x) ↔
    ∃ c F, FlowForm (ball p R) I u c F ∧ ∀ z ∈ s '' ball p R, JetSpans F I z := by
  constructor
  · rintro ⟨hu,hs⟩
    obtain ⟨c,F,h⟩ := (flow_classification hr hp hi hc hn).mp hu
    refine ⟨c,F,h,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (h.spans (open_ball p R) (ball_in_upper hp) hx).mp (hs x hx)
  · rintro ⟨c,F,h,hs⟩
    refine ⟨(flow_classification hr hp hi hc hn).mpr ⟨c,F,h⟩,?_⟩
    intro x hx
    exact (h.spans (open_ball p R) (ball_in_upper hp) hx).mpr (hs _ (mem_image_of_mem s hx))

end Heat.Weighted
