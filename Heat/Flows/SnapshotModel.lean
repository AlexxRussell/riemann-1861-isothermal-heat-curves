module

public import Heat.Flows.SnapshotCyclic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

open Quadratic

variable {P Q v : Point} {z : ℝ → Scalar} {t : ℝ}

def Agrees (B : Set Point) (I : Set ℝ) (u z : ℝ → Scalar) :=
  ∀ t ∈ I, EqOn (u t) (z t) B

theorem Agrees.classical (e : Agrees B I u z) (ho : IsOpen B) (hi : IsOpen I)
    (h : ClassicalOn B I z) : ClassicalOn B I u := by
  have hl (s) (hs : s ∈ I) (x) (hx : x ∈ B) :
      u s =ᶠ[𝓝 x] z s := (e s hs).eventuallyEq_of_mem (ho.mem_nhds hx)
  refine ⟨caloric_congr ho hi (fun t ht x hx => (e t ht hx).symm) h.heat,?_,?_,?_⟩
  · intro s hs x hx
    apply (h.field s hs x hx).congr
    filter_upwards [(hi.prod ho).mem_nhds (show (s,x) ∈ I ×ˢ B from ⟨hs,hx⟩)] with y hy
    exact (e _ hy.1 hy.2).symm
  · intro s hs x hx i
    apply (h.grad s hs x hx i).congr
    filter_upwards [(hi.prod ho).mem_nhds (show (s,x) ∈ I ×ˢ B from ⟨hs,hx⟩)] with y hy
    exact (coord_congr (hl _ hy.1 _ hy.2) i).symm
  intro s hs x hx
  apply (h.lap s hs x hx).congr
  filter_upwards [(hi.prod ho).mem_nhds (show (s,x) ∈ I ×ˢ B from ⟨hs,hx⟩)] with y hy
  exact (lap_congr (hl _ hy.1 _ hy.2)).symm

theorem Agrees.spans (e : Agrees B I u z) (ho : IsOpen B) (hp : p ∈ B) :
    Spanning u I p ↔ Spanning z I p := by
  have he : EqOn (fun s => gradient (u s) p) (fun s => gradient (z s) p) I :=
    fun s hs => grad_congr ((e s hs).eventuallyEq_of_mem (ho.mem_nhds hp))
  rw [Spanning,Spanning,he.image_eq]

theorem Agrees.basic (e : Agrees B I u (solution f g P Q v))
    (hf : basicOnArcs a b B f) (hg : basicOnArcs a b B g) :
    ∀ s ∈ I, basicOnArcs a b B (u s) := by
  intro s hs x hx y hy z hz
  rw [e s hs (on_arc hy).1,e s hs (on_arc hz).1,solution,eval,eval,
    hf x hx _ hy _ hz,hg x hx _ hy _ hz]

theorem Agrees.whole (e : Agrees B I u (solution f g P Q v))
    (hf : basicOnFibres a b B f) (hg : basicOnFibres a b B g) :
    ∀ s ∈ I, basicOnFibres a b B (u s) := by
  intro s hs y hy z hz he
  rw [e s hs hy,e s hs hz,solution,eval,eval,hf _ hy _ hz he,hg _ hy _ hz he]

def nonscalar (P Q : Point) := P 1 ≠ 0 ∨ Q 0 ≠ 0 ∨ P 0 ≠ Q 1

theorem nonscalar_iff : nonscalar P Q ↔ ∃ v, cyclic P Q v := by
  constructor
  · intro h
    by_cases hp : P 1 = 0
    · by_cases hq : Q 0 = 0
      · have hh := (h.resolve_left (not_not.mpr hp)).resolve_left (not_not.mpr hq)
        exact ⟨![1,1,0],by simp [cyclic,area,action_apply,hp,hq,sub_ne_zero,hh.symm]⟩
      exact ⟨![0,1,0],by simp [cyclic,area,action_apply,hq]⟩
    exact ⟨![1,0,0],by simp [cyclic,area,action_apply,hp]⟩
  rintro ⟨v,hv⟩
  by_contra hn
  unfold nonscalar at hn
  push Not at hn
  apply hv
  simp [area,action_apply,hn.1,hn.2.1,hn.2.2]
  ring

section Evolution
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

lemma evolve_injective (A : V →L[ℝ] V) (t : ℝ) :
    Function.Injective (fun v => evolve A v t) := by
  have hm (D : V →L[ℝ] V) :
      D ∈ Metric.eball 0 (NormedSpace.expSeries ℝ (V →L[ℝ] V)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have he := NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl (t • A)).neg_left
    (hm _) (hm _)
  rw [neg_add_cancel,NormedSpace.exp_zero] at he
  apply Function.LeftInverse.injective (g := fun z => NormedSpace.exp (-(t • A)) z)
  intro w
  exact congrArg (fun D : V →L[ℝ] V => D w) he.symm

end Evolution

/-- The two spatial modes and their Laplacian rows. -/
structure Model (B : Set Point) (a b f g : Scalar) (P Q : Point) : Prop where
  chart : Chart B f g
  left : basicOnArcs a b B f
  right : basicOnArcs a b B g
  closed : Closed B f g P Q
  nontrivial : nonscalar P Q

lemma System.model (h : System B I a b u) (hmax : Maximal B a b) (hc : IsPreconnected I)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (ha : Active B (u t) (u s)) :
    ∃ P Q, Model B a b (u t) (u s) P Q := by
  obtain ⟨h₀,P,Q,he⟩ := h.closed hmax ht hs ha
  obtain ⟨p,hp,hp'⟩ := ha
  have ha : Active B (u t) (u s) := ⟨p,hp,hp'⟩
  have hh := (h.rigidity hmax ht hs ha).2.2
  obtain ⟨v,hv⟩ := he.exponential h₀ ⟨p,hp⟩ h.time hc ht h.heat.heat hh
  have hv' : Agrees B I u (solution (u t) (u s) P Q v) := hv
  have hn := (solution_spans h₀ hp h.time ⟨t,ht⟩).mp
    ((hv'.spans h.dom hp).mp (h.spans _ hp))
  exact ⟨P,Q,h₀,h.basic t ht,h.basic s hs,he,nonscalar_iff.mpr ⟨v,hn⟩⟩

lemma Model.realize (m : Model B a b f g P Q) (h : Chart B a b) (hc : IsPreconnected B)
    (hi : IsOpen I) (hn : I.Nonempty) (hv : cyclic P Q v) :
    System B I a b (solution f g P Q v) := by
  have hh : Agrees B I (solution f g P Q v) (solution f g P Q v) :=
    fun _ _ _ _ => rfl
  exact ⟨h,hc,hi,m.closed.classical m.chart hi v,hh.basic m.left m.right,
    fun _ hx => (solution_spans m.chart hx hi hn).mpr hv⟩

/-- Arbitrary nonempty connected time intervals use the very same
three real parameters. Parameter zero time may lie outside the interval. -/
theorem System.solution_iff (h : System B I a b u) (hmax : Maximal B a b)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (ha : Active B (u t) (u s))
    (e : Closed B (u t) (u s) P Q)
    {J : Set ℝ} (hi : IsOpen J) (hc : IsPreconnected J) (hn : J.Nonempty) :
    ClassicalOn B J z ∧ (∀ r ∈ J, basicOnArcs a b B (z r)) ↔
      ∃! v : Point, Agrees B J z (solution (u t) (u s) P Q v) := by
  obtain ⟨p,hp,hp'⟩ := ha
  have ha : Active B (u t) (u s) := ⟨p,hp,hp'⟩
  have hq := (h.closed hmax ht hs ha).1
  constructor
  · rintro ⟨hz,hb⟩
    have hh (r) (hr : r ∈ J) : AffineSpace B (u t) (u s) (z r) :=
      (h.space_affine hmax ht hs ha).mp
        ⟨hz.spatial_analytic h.dom hi _ hr,hb _ hr,lap_basic hi hz.heat hb hr⟩
    obtain ⟨r,hr⟩ := hn
    obtain ⟨v,hv⟩ := e.exponential hq ⟨p,hp⟩ hi hc hr hz.heat hh
    refine ⟨v,hv,?_⟩
    intro w hw
    apply evolve_injective (action P Q) r
    apply eval_injective hq ⟨p,hp⟩
    intro y hy
    exact (hw r hr hy).symm.trans (hv r hr hy)
  rintro ⟨v,hv,_⟩
  exact ⟨hv.classical h.dom hi (e.classical hq hi v),
    hv.basic (h.basic t ht) (h.basic s hs)⟩


/-- Global existence at rank four for the connected-arc convention. -/
theorem classify_arcs (h : Chart B a b) (hc : IsPreconnected B)
    (hmax : Maximal B a b) (hi : IsOpen I) (hk : IsPreconnected I) (hn : I.Nonempty) :
    (∃ u, System B I a b u) ↔ ∃ f g P Q, Model B a b f g P Q := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨p,hp,h₀⟩ := hmax
    obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (hu.spans p hp)
    exact ⟨u t,u s,hu.model ⟨p,hp,h₀⟩ hk ht hs ⟨p,hp,hr⟩⟩
  rintro ⟨f,g,P,Q,hm⟩
  obtain ⟨w,hw⟩ := nonscalar_iff.mp hm.nontrivial
  exact ⟨_,hm.realize h hc hi hn hw⟩

/-- Global existence at rank four for whole fibres. The sole extra
condition is the descent of the two affine spatial coordinates. -/
theorem classify_whole (h : Chart B a b) (hc : IsPreconnected B)
    (hmax : Maximal B a b) (hi : IsOpen I) (hk : IsPreconnected I) (hn : I.Nonempty) :
    (∃ u, ClassicalOn B I u ∧ (∀ t ∈ I, basicOnFibres a b B (u t)) ∧
      ∀ x ∈ B, Spanning u I x) ↔
    ∃ f g P Q, Model B a b f g P Q ∧ basicOnFibres a b B f ∧ basicOnFibres a b B g := by
  constructor
  · rintro ⟨u,hu,hb,hs⟩
    have hw : System B I a b u := ⟨h,hc,hi,hu,fun _ ht => on_components (hb _ ht),hs⟩
    obtain ⟨p,hp,h₀⟩ := hmax
    obtain ⟨i,hi',j,hj,hr⟩ := spanning_pair (hs _ hp)
    obtain ⟨P,Q,hm⟩ := hw.model ⟨p,hp,h₀⟩ hk hi' hj ⟨p,hp,hr⟩
    exact ⟨u i,u j,P,Q,hm,hb i hi',hb j hj⟩
  rintro ⟨f,g,P,Q,hm,hf,hg⟩
  obtain ⟨w,hw⟩ := nonscalar_iff.mp hm.nontrivial
  have hz := hm.realize h hc hi hn hw
  have he : Agrees B I (solution f g P Q w) (solution f g P Q w) := fun _ _ _ _ => rfl
  exact ⟨_,hz.heat,he.whole hf hg,hz.spans⟩


/-- One pair, one nonscalar affine generator, and a unique three-parameter
flow formula for every open time interval. This also classifies solutions
that do not themselves span. -/
theorem rank_four (h : System B I a b u) (hmax : Maximal B a b)
    (hc : IsPreconnected I) (hb : ∀ t ∈ I, basicOnFibres a b B (u t)) :
    ∃ t ∈ I, ∃ s ∈ I, ∃ P Q,
      Model B a b (u t) (u s) P Q ∧ basicOnFibres a b B (u t) ∧ basicOnFibres a b B (u s) ∧
      (∀ c, Space B a b c ↔ AffineSpace B (u t) (u s) c) ∧
      ∀ J : Set ℝ, IsOpen J → IsPreconnected J → J.Nonempty →
        (∀ z, (ClassicalOn B J z ∧ (∀ r ∈ J, basicOnArcs a b B (z r))) ↔
          ∃! v : Point, Agrees B J z (solution (u t) (u s) P Q v)) ∧
        (∀ z, (ClassicalOn B J z ∧ (∀ r ∈ J, basicOnFibres a b B (z r))) ↔
          ∃! v : Point, Agrees B J z (solution (u t) (u s) P Q v)) ∧
        (∀ v, ClassicalOn B J (solution (u t) (u s) P Q v) ∧
          ∀ x ∈ B, Spanning (solution (u t) (u s) P Q v) J x ↔ cyclic P Q v) := by
  obtain ⟨x,hx,hx'⟩ := hmax
  have hm : Maximal B a b := ⟨x,hx,hx'⟩
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans _ hx)
  have ha : Active B (u t) (u s) := ⟨x,hx,hr⟩
  obtain ⟨P,Q,e⟩ := h.model hm hc ht hs ha
  refine ⟨t,ht,s,hs,P,Q,e,hb t ht,hb s hs,(h.rigidity hm ht hs ha).2.1,?_⟩
  intro J hi hk hn
  have hh (z) := h.solution_iff (z := z) hm ht hs ha e.closed hi hk hn
  refine ⟨hh,?_,fun v => ⟨e.closed.classical e.chart hi v,
    fun _ hy => solution_spans e.chart hy hi hn⟩⟩
  intro z
  constructor
  · rintro ⟨hz,he⟩
    exact (hh z).mp ⟨hz,fun _ ht' => on_components (he _ ht')⟩
  intro he
  have hz := ((hh z).mpr he).1
  obtain ⟨v,hv,_⟩ := he
  exact ⟨hz,hv.whole (hb t ht) (hb s hs)⟩

end Snapshot
end Heat.Flows
