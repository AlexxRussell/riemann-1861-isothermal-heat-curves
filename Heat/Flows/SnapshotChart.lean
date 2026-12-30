module

public import Heat.Helmholtz.Dense
public import Heat.Flows.ClassicalHeat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

/-- Smooth labels on the physical domain. No analytic coordinates
are assumed in this definition. -/
structure Chart (B : Set Point) (a b : Scalar) : Prop where
  dom : IsOpen B
  left : ∀ x ∈ B, ContDiffAt ℝ 2 a x
  right : ∀ x ∈ B, ContDiffAt ℝ 2 b x
  reg : ∀ x ∈ B, regular a b x

lemma Chart.restrict (h : Chart B a b) (ho : IsOpen U) (hs : U ⊆ B) : Chart U a b :=
  ⟨ho,fun _ hx => h.left _ (hs hx),fun _ hx => h.right _ (hs hx),
    fun _ hx => h.reg _ (hs hx)⟩

lemma Chart.gradient_germ (h : Chart B a b) (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y)
    (he : basicOnArcs a b B f) (hp : p ∈ B) :
    ∃ r s : ℝ, ∀ᶠ x in 𝓝 p, a x = a p → b x = b p →
      gradient f x = r • gradient a x + s • gradient b x := by
  obtain ⟨F,hF,he'⟩ := local_profile h.dom hp (h.left _ hp) (h.right _ hp)
    (h.reg _ hp) (hf _ hp) he
  refine ⟨fderiv ℝ F (pair a b p) e₁,fderiv ℝ F (pair a b p) e₂,?_⟩
  filter_upwards [h.dom.mem_nhds hp,eventually_eventually_nhds.mpr he'] with y hy hw ha hb
  have hz : pair a b y = pair a b p := pair_eq_iff.mpr ⟨ha,hb⟩
  have hd : DifferentiableAt ℝ F (pair a b y) := hz.symm ▸ hF.differentiableAt (by decide)
  rw [grad_congr (a := f) (b := F ∘ pair a b) hw,
    grad_chain ((h.left _ hy).differentiableAt (by decide))
      ((h.right _ hy).differentiableAt (by decide)) hd,hz]

/-- The same two gradient coefficients work everywhere on a connected arc,
including points beyond the initial coordinate neighbourhood. -/
theorem Chart.gradient_arc (h : Chart B a b) (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y)
    (he : basicOnArcs a b B f) (hp : p ∈ B) :
    ∃ r s : ℝ, ∀ x ∈ arc a b B p, gradient f x = r • gradient a x + s • gradient b x := by
  obtain ⟨r,s,hrs⟩ := h.gradient_germ hf he hp
  let P (y : Point) := gradient f y = r • gradient a y + s • gradient b y
  refine ⟨r,s,propagate (P := P) isPreconnected_connectedComponentIn ?_
    (mem_arc a b hp) (hrs.self_of_nhds rfl rfl)⟩
  intro y hy
  have hm := (on_arc hy).1
  obtain ⟨v,w,hvw⟩ := h.gradient_germ hf he hm
  have h₀ := hvw.self_of_nhds rfl rfl
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hvw]
    with z hz hw
  rw [arc_eq hy] at hz
  have hz' := on_arc hz
  have h₁ := hw hz'.2.1 hz'.2.2
  constructor
  · intro hh
    obtain ⟨rfl,rfl⟩ := unique_coefficients (h.reg _ hm) (h₀.symm.trans hh)
    exact h₁
  intro hh
  obtain ⟨rfl,rfl⟩ := unique_coefficients (h.reg _ hz'.1) (h₁.symm.trans hh)
  exact h₀

lemma Chart.arc_closed (h : Chart B a b) (hp : p ∈ B) (hx : x ∈ B)
    (hc : x ∈ closure (arc a b B p)) : x ∈ arc a b B p := by
  let S := arc a b B p
  have hs : IsPreconnected (insert x S) :=
    (show IsPreconnected S from isPreconnected_connectedComponentIn).subset_closure
      (subset_insert _ _) (insert_subset hc subset_closure)
  have hh : pair a b x = pair a b p := by
    by_contra hn
    have he := (pair_continuous (h.left x hx).continuousAt
      (h.right x hx).continuousAt).eventually_ne hn
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hc _ he
    exact hy (pair_eq_iff.mpr (on_arc hy').2)
  have hu : insert x S ⊆ fibre a b B p := insert_subset
    ⟨hx,pair_eq_iff.mp hh⟩ (connectedComponentIn_subset _ _)
  exact hs.subset_connectedComponentIn (mem_insert_of_mem x (mem_arc a b hp)) hu
    (mem_insert _ _)


/-- An invertible change of labels separates the same nearby plaques.
Freeze a common transverse coordinate and apply the inverse function
theorem to the two triples of functions. -/
lemma local_inverse {F G : Labels → ℝ}
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p)
    (hF : f =ᶠ[𝓝 p] F ∘ pair a b) (hG : g =ᶠ[𝓝 p] G ∘ pair a b)
    (hr : regular f g p) {k : ℝ}
    (he : gradient f p ⨯₃ gradient g p = k • (gradient a p ⨯₃ gradient b p)) :
    ∀ᶠ y in 𝓝 p, f y = f p → g y = g p → pair a b y = pair a b p := by
  obtain ⟨i,hi⟩ := regular_coordinate hr
  let c := fun z : Point => z i
  have hc : ContDiffAt ℝ 2 c p := by unfold c; fun_prop
  have hh : gradient c p ⬝ᵥ (gradient a p ⨯₃ gradient b p) ≠ 0 := by
    rw [he,dotProduct_smul] at hi
    exact right_ne_zero_of_mul hi
  obtain ⟨m,hm,hmd,_,hm'⟩ := chart_inverse ha hb hc hh
  obtain ⟨n,hn,_,hn',_⟩ := chart_inverse hf hg hc hi
  let l := fun y => join (pair a b y) (c p)
  have hl : ContinuousAt l p := (join_smooth (c p)).continuous.continuousAt.comp
    (pair_continuous ha.continuousAt hb.continuousAt)
  have hm₀ : Tendsto (m ∘ l) (𝓝 p) (𝓝 p) := by
    have hd : ContinuousAt m (l p) := hmd.continuousAt
    have h₀ : (m ∘ l) p = p := hm
    simpa only [h₀] using (hd.comp hl).tendsto
  have hm₁ : ∀ᶠ z in 𝓝 (l p), tripleMap a b c (m z) = z := hm'
  filter_upwards [hF,hG,hl.eventually hm₁,hm₀.eventually hn',
    hm₀.eventually hF,hm₀.eventually hG] with y hy hz hmy hny hfy hgy h₁ h₂
  have hq : pair a b (m (l y)) = pair a b y := chart_pair hmy
  have h₃ : c (m (l y)) = c p := congrFun hmy 2
  have h₄ : f (m (l y)) = f p :=
    hfy.trans ((congrArg F hq).trans (hy.symm.trans h₁))
  have h₅ : g (m (l y)) = g p :=
    hgy.trans ((congrArg G hq).trans (hz.symm.trans h₂))
  change n (tripleMap f g c (m (l y))) = m (l y) at hny
  have h₆ : tripleMap f g c (m (l y)) = tripleMap f g c p := by
    rw [tripleMap,tripleMap,h₃,h₄,h₅]
  rw [h₆,hn] at hny
  exact hq.symm.trans (congrArg (pair a b) hny.symm)


/-- A pair of arc-basic functions regular at a single point is regular on
the entire arc. Its own connected component is exactly that arc even if
the pair has singular points elsewhere. -/
theorem Chart.change (h : Chart B a b)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ B, ContDiffAt ℝ 2 g y)
    (hF : basicOnArcs a b B f) (hG : basicOnArcs a b B g)
    (hp : p ∈ B) (hr : regular f g p) :
    arc a b B p = arc f g B p ∧ arcRank a b B p = arcRank f g B p ∧
      ∀ x ∈ arc f g B p, regular f g x := by
  obtain ⟨r,s,h₁⟩ := h.gradient_arc hf hF hp
  obtain ⟨t,v,h₂⟩ := h.gradient_arc hg hG hp
  have h₀ := mem_arc a b hp
  have hn := ((regular_transform (h₁ _ h₀) (h₂ _ h₀)).mp hr).1
  have hreg (x) (hx : x ∈ arc a b B p) : regular f g x :=
    (regular_transform (h₁ _ hx) (h₂ _ hx)).mpr ⟨hn,h.reg _ (on_arc hx).1⟩
  have incl : arc a b B p ⊆ arc f g B p := by
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn h₀
    exact fun x hx => ⟨(on_arc hx).1,hF p hp x hx p h₀,hG p hp x hx p h₀⟩
  have rev : arc f g B p ⊆ arc a b B p := by
    suffices ∀ x ∈ arc f g B p, x ∈ arc a b B p from fun _ hx => this _ hx
    refine propagate (P := fun y => y ∈ arc a b B p)
      isPreconnected_connectedComponentIn ?_ (mem_arc f g hp) h₀
    intro x hx
    have hm := (on_arc hx).1
    by_cases hw : x ∈ arc a b B p
    · obtain ⟨F,_,he⟩ := local_profile h.dom hm (h.left _ hm) (h.right _ hm)
        (h.reg _ hm) (hf _ hm) hF
      obtain ⟨G,_,he'⟩ := local_profile h.dom hm (h.left _ hm) (h.right _ hm)
        (h.reg _ hm) (hg _ hm) hG
      have hj := local_inverse (h.left _ hm) (h.right _ hm) (hf _ hm) (hg _ hm)
        he he' (hreg x hw) (k := r*v-s*t) (by rw [h₁ _ hw,h₂ _ hw,cross_change])
      obtain ⟨σ,hσ,_,_,hsec⟩ := arc_section h.dom hm (h.left _ hm) (h.right _ hm) (h.reg _ hm)
      filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hj,
        eventually_nhdsWithin_of_eventually_nhds hsec] with y hy heq hsy
      rw [arc_eq hx] at hy
      have hxy := (on_arc hy).2
      rw [heq hxy.1 hxy.2,hσ] at hsy
      apply iff_of_true hw
      rw [arc_eq hw,← arc_eq (show x ∈ arc a b B y from hsy)]
      exact mem_arc a b (on_arc hy).1
    have hn' : x ∉ closure (arc a b B p) := fun hcl => hw (h.arc_closed hp hm hcl)
    exact eventually_nhdsWithin_of_eventually_nhds
      ((isClosed_closure.isOpen_compl.eventually_mem hn').mono
        fun _ hy => iff_of_false hw (fun hy' => hy (subset_closure hy')))
  have eq := Subset.antisymm incl rev
  refine ⟨eq,?_,fun _ hx => hreg _ (rev hx)⟩
  change rankOn a b (arc a b B p) = rankOn f g (arc f g B p)
  rw [← eq]
  exact (rank_transform hn h₁ h₂).symm

end Snapshot
end Heat.Flows
