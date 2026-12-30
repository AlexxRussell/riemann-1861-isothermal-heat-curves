module

public import Heat.Flows.SnapshotChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point}

/-- Nearby representatives on each side can always be joined in a fibre
when their labels agree. -/
def Linked (a b : Scalar) (B : Set Point) (x y : Point) :=
  ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ r ∈ U, ∀ s ∈ V, pair a b r = pair a b s → s ∈ arc a b B r

lemma arc_symm (hp : p ∈ B) (hx : x ∈ arc a b B p) : p ∈ arc a b B x := by
  rw [← arc_eq hx]
  exact mem_arc _ _ hp

theorem Chart.near_diagonal (h : Chart B a b) (hx : x ∈ B) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, pair a b y = pair a b z → z ∈ arc a b B y := by
  obtain ⟨σ,_,_,_,hσ⟩ := arc_section h.dom hx (h.left _ hx) (h.right _ hx) (h.reg _ hx)
  let U := {y | y ∈ B ∧ σ (pair a b y) ∈ arc a b B y}
  refine ⟨U,(h.dom.eventually_mem hx).and hσ,?_⟩
  intro y hy z hz he
  have hh := hy.2
  have hz' := hz.2
  rw [he] at hh
  rw [arc_eq hh,← arc_eq hz']
  exact mem_arc _ _ hz.1

lemma Chart.link_trans (h : Chart B a b) (hxy : x ∈ B) (hy : y ∈ B)
    (he : pair a b x = pair a b y) (h₁ : Linked a b B x y) (h₂ : Linked a b B y z) :
    Linked a b B x z := by
  obtain ⟨U,hu,V,hv,h₀⟩ := h₁
  obtain ⟨S,hs,T,ht,h₃⟩ := h₂
  obtain ⟨σ,hσ,hc,hq,_⟩ := arc_section h.dom hy (h.left _ hy) (h.right _ hy) (h.reg _ hy)
  have H : ∀ᶠ q in 𝓝 (pair a b y), σ q ∈ V ∩ S :=
    hc.continuousAt.eventually (by rw [hσ];exact inter_mem hv hs)
  have hd := pair_continuous (h.left x hxy).continuousAt (h.right x hxy).continuousAt
  have hk : ∀ᶠ r in 𝓝 x, σ (pair a b r) ∈ V ∩ S ∧ pair a b (σ (pair a b r)) = pair a b r :=
    hd.eventually (by rw [he]; exact H.and hq)
  refine ⟨_,inter_mem hu hk,T,ht,?_⟩
  intro r hr s hs' he'
  have hh := h₀ r hr.1 _ hr.2.1.1 hr.2.2.symm
  rw [arc_eq hh]
  exact h₃ _ hr.2.1.2 s hs' (hr.2.2.trans he')


/-- The connected-arc relation is open in the space of pairs with
equal labels. -/
theorem Chart.link (h : Chart B a b) (hp : p ∈ B) (hy : y ∈ arc a b B p) :
    Linked a b B p y := by
  obtain ⟨U,hu,hh⟩ := h.near_diagonal hp
  have h₀ : Linked a b B p p := ⟨U,hu,U,hu,hh⟩
  refine propagate (P := Linked a b B p) isPreconnected_connectedComponentIn
    ?_ (mem_arc a b hp) h₀ _ hy
  intro x hx
  obtain ⟨V,hv,he⟩ := h.near_diagonal (on_arc hx).1
  have hm : ∀ᶠ z in 𝓝 x, V ∈ 𝓝 z := eventually_eventually_nhds.mpr hv
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hm] with z hz hv'
  exact ⟨fun h₁ => h.link_trans hp (on_arc hx).1 (pair_eq_iff.mpr (on_arc hx).2).symm
      h₁ ⟨V,hv,V,hv',he⟩,
    fun h₂ => h.link_trans hp (on_arc hz).1 (pair_eq_iff.mpr (on_arc hz).2).symm
      h₂ ⟨V,hv',V,hv,he⟩⟩

theorem Chart.transport (h : Chart B a b) (hp : p ∈ B) (hy : y ∈ arc a b B p) :
    ∃ σ : Point → Point, σ p = y ∧ ContinuousAt σ p ∧ ∀ᶠ x in 𝓝 p, σ x ∈ arc a b B x := by
  obtain ⟨U,hu,V,hv,he⟩ := h.link hp hy
  have hy' := (on_arc hy).1
  obtain ⟨σ,hσ,hc,hq,_⟩ := arc_section h.dom hy' (h.left _ hy') (h.right _ hy')
    (h.reg _ hy')
  have hm := (pair_eq_iff.mpr (on_arc hy).2).symm
  have hd := pair_continuous (h.left _ hp).continuousAt (h.right _ hp).continuousAt
  have ht : Tendsto (pair a b) (𝓝 p) (𝓝 (pair a b y)) := hm ▸ hd.tendsto
  refine ⟨σ ∘ pair a b,by rw [Function.comp_apply,hm,hσ],?_,?_⟩
  · exact (show ContinuousAt σ (pair a b p) from hm.symm ▸ hc.continuousAt).comp hd
  filter_upwards [hu,ht.eventually hq,
    ht.eventually (hc.continuousAt.eventually (show V ∈ 𝓝 (σ (pair a b y)) by rwa [hσ]))]
    with x hx heq hV
  exact he _ hx _ hV heq.symm

end Snapshot
end Heat.Flows
