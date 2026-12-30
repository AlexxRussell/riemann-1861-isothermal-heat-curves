module

public import Heat.Weighted.Local
public import Heat.Weighted.Level

@[expose] public section

/-! Global descent of every C² snapshot which, together with its
Laplacian, is constant on connected fibre arcs. The connectedness required
for this step holds on every ball in the upper half-space. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


def BasicSlice (B : Set Point) (u : Scalar) : Prop :=
  (∀ x ∈ B, ContDiffAt ℝ 2 u x) ∧ basicOnArcs H Q B u ∧ basicOnArcs H Q B (laplacian u)

def SliceForm (B : Set Point) (u : Scalar) (c : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ z ∈ s '' B, ContDiffAt ℝ 2 f z) ∧ ∀ x ∈ B, u x = H x * f (s x) + c

variable {B : Set Point} {p x y : Point} {u : Scalar} {c R : ℝ} {f : ℝ → ℝ}

theorem scaled_basic (ho : IsOpen B) (hB : B ⊆ upper)
    (hl : ∀ z, IsPreconnected (level B z)) (hu : BasicSlice B u)
    (hc : ∀ x ∈ B, offset u x = c)
    (hx : x ∈ B) (hy : y ∈ B) (hs : s x = s y) :
    scaled u c x = scaled u c y := by
  let S := level B (s y)
  have h (p) (hp : p ∈ S) :
      ∀ᶠ q in 𝓝[S] p, scaled u c p = scaled u c q := by
    have he := scaled_local ho hB hp.1 (hu.1 p hp.1) hu.2.1 hu.2.2 (hc _ hp.1)
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds he]
      with q hq he'
    exact (he' (hq.2.trans hp.2.symm)).symm
  exact (hl (s y)).induction₂ (fun x y => scaled u c x = scaled u c y) h
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ⟨hx,hs⟩ ⟨hy,rfl⟩

lemma s_open (ho : IsOpen B) : IsOpen (s '' B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  filter_upwards [near_vertical ho hx] with z hz
  exact ⟨_,hz,s_vertical _ _⟩

lemma slice_smooth (ho : IsOpen B) (hB : B ⊆ upper)
    (hu : ∀ x ∈ B, ContDiffAt ℝ 2 u x) (h : ∀ x ∈ B, u x = H x * f (s x) + c) :
    ∀ z ∈ s '' B, ContDiffAt ℝ 2 f z := by
  rintro _ ⟨x,hx,rfl⟩
  have hd : ContDiffAt ℝ 2 u (vertical x (s x)) := by simpa using hu x hx
  have hf : ContDiffAt ℝ 2 (fun z => (u (vertical x z)-c)/H x) (s x) :=
    ((hd.comp (s x) (vertical_smooth x).contDiffAt).sub contDiffAt_const).div_const _
  apply hf.congr_of_eventuallyEq
  filter_upwards [near_vertical ho hx] with z hz
  rw [h _ hz,H_vertical,s_vertical,add_sub_cancel_right,mul_div_cancel_left₀ _ (H_pos (hB hx)).ne']

theorem slice_descent (ho : IsOpen B) (hB : B ⊆ upper)
    (hc : IsPreconnected B) (hn : B.Nonempty) (hl : ∀ z, IsPreconnected (level B z))
    (hu : BasicSlice B u) :
    ∃ c f, SliceForm B u c f := by
  obtain ⟨c,he⟩ := offset_constant ho hc hB hn hu.1 hu.2.1 hu.2.2
  have h (z : ℝ) (hz : z ∈ s '' B) : ∃ x ∈ B, s x = z := hz
  choose! g hg hg' using h
  let f := scaled u c ∘ g
  have hf (x) (hx : x ∈ B) : u x = H x * f (s x) + c := by
    have hs := mem_image_of_mem s hx
    have eq : f (s x) = scaled u c x :=
      scaled_basic ho hB hl hu he (hg _ hs) hx (hg' _ hs)
    rw [eq,scaled,mul_div_cancel₀ _ (H_pos (hB hx)).ne',sub_add_cancel]
  exact ⟨c,f,slice_smooth ho hB hu.1 hf,hf⟩

lemma SliceForm.lap (ho : IsOpen B) (hB : B ⊆ upper) (hu : SliceForm B u c f)
    (hx : x ∈ B) : laplacian u x = H x * (2 * deriv (deriv f) (s x)) := by
  have he : u =ᶠ[𝓝 x] heat (fun _ => f) c 0 :=
    Filter.eventually_of_mem (ho.mem_nhds hx) (fun _ hy => hu.2 _ hy)
  rw [lap_congr he,lap_heat (hB hx) (hu.1 _ (mem_image_of_mem s hx))]

lemma SliceForm.basic (ho : IsOpen B) (hB : B ⊆ upper) (hu : SliceForm B u c f) :
    BasicSlice B u := by
  refine ⟨?_,on_components ?_,on_components ?_⟩
  · intro x hx
    have he : u =ᶠ[𝓝 x] heat (fun _ => f) c 0 :=
      Filter.eventually_of_mem (ho.mem_nhds hx) (fun _ hy => hu.2 _ hy)
    exact (smooth_heat (F := fun _ => f) (t := 0) (hB hx)
      (hu.1 _ (mem_image_of_mem s hx)) c).congr_of_eventuallyEq he
  · intro x hx y hy e
    obtain ⟨hH,hQ⟩ := pair_eq_iff.mp e
    rw [hu.2 x hx,hu.2 y hy,hH,(same_pair (hB hy) hH).mp hQ]
  · intro x hx y hy e
    obtain ⟨hH,hQ⟩ := pair_eq_iff.mp e
    rw [hu.lap ho hB hx,hu.lap ho hB hy,hH,(same_pair (hB hy) hH).mp hQ]

theorem slice_classification (hr : 0 < R) (hp : R ≤ p 1) :
    BasicSlice (ball p R) u ↔ ∃ c f, SliceForm (ball p R) u c f := by
  exact ⟨slice_descent (open_ball p R) (ball_in_upper hp) (preconnected_ball p R)
    ⟨p,mem_ball hr⟩ (level_preconnected hp),fun ⟨_,_,h⟩ => h.basic (open_ball p R) (ball_in_upper hp)⟩

end Heat.Weighted
