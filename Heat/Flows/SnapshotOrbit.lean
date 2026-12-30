module

public import Heat.Flows.SnapshotKilling
public import Heat.Flows.Form
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {G : Generator} {y z : Point}

/-- Only connected time intervals that stay in the domain count.
This distinguishes different pieces of a cut helical orbit. -/
def Piece (B : Set Point) (G : Generator) (x y : Point) : Prop :=
  ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ 0 ∈ J ∧ MapsTo (G.orbit x) J B ∧
    ∃ s ∈ J, G.orbit x s = y

lemma orbit_cont (hg : G.Admissible B) (x : Point) : Continuous (G.orbit x) :=
  continuous_iff_continuousAt.mpr fun _ => (hg.path _ _).continuousAt

/-- The velocity fields are affine with skew linear part. The squared
distance of two integral curves is constant. -/
lemma orbit_add (hg : G.Admissible B) (x : Point) (s t : ℝ) :
    G.orbit (G.orbit x s) t = G.orbit x (s+t) := by
  let f := fun r => G.orbit (G.orbit x s) r - G.orbit x (s+r)
  have hd (r : ℝ) : HasDerivAt f (G.angular ⨯₃ f r) r := by
    have h₁ := hg.path (G.orbit x s) r
    have h₂ := (hg.path x (s+r)).scomp r ((hasDerivAt_id' r).const_add s)
    apply (h₁.fun_sub h₂).congr_deriv
    simp only [Generator.velocity,motion,f,one_smul,map_sub,add_sub_add_left_eq_sub]
  have hh (r : ℝ) (_ : r ∈ (univ : Set ℝ)) :
      HasDerivAt (fun v => f v ⬝ᵥ f v) 0 r := by
    apply (Quadratic.Vec.dot (hd r) (hd r)).congr_deriv
    rw [dotProduct_comm _ (f r),dot_cross_self,zero_add]
  have he := constant_on_interval isOpen_univ isPreconnected_univ hh t (mem_univ _) 0 (mem_univ _)
  have hz : f 0 = 0 := by simp [f]
  rw [hz,zero_dotProduct] at he
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp he)

lemma Piece.trans (hg : G.Admissible B) (h₁ : Piece B G x y)
    (h₂ : Piece B G y z) : Piece B G x z := by
  obtain ⟨U,ho,hc,h₀,hm,s,hs,rfl⟩ := h₁
  obtain ⟨V,hp,hd,hv,hn,t,ht,rfl⟩ := h₂
  let e := Homeomorph.addLeft s
  have he : s ∈ e '' V := ⟨0,hv,add_zero s⟩
  refine ⟨U ∪ e '' V,ho.union (e.isOpenMap V hp),
    IsPreconnected.union s hs he hc (hd.image e e.continuous.continuousOn),
    Or.inl h₀,?_,s+t,Or.inr ⟨t,ht,rfl⟩,(orbit_add hg x s t).symm⟩
  rintro v (hv'|⟨r,hr,rfl⟩)
  · exact hm hv'
  change G.orbit x (s+r) ∈ B
  rw [← orbit_add hg]
  exact hn hr

lemma Piece.symm (hg : G.Admissible B) (h : Piece B G x y) : Piece B G y x := by
  obtain ⟨U,ho,hc,h₀,hm,s,hs,rfl⟩ := h
  let e := Homeomorph.addLeft (-s)
  refine ⟨e '' U,e.isOpenMap U ho,hc.image e e.continuous.continuousOn,⟨s,hs,neg_add_cancel _⟩,
    ?_,-s,⟨0,h₀,add_zero _⟩,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    change G.orbit (G.orbit x s) (-s+r) ∈ B
    rw [orbit_add hg,add_neg_cancel_left]
    exact hm hr
  rw [orbit_add hg,add_neg_cancel,Generator.orbit_zero]


lemma Piece.mem_arc (hg : G.Admissible B) (ha : G.Invariant B a) (hb : G.Invariant B b)
    (hx : x ∈ B) (hp : Piece B G x y) : y ∈ arc a b B x := by
  obtain ⟨U,ho,hc,h₀,hm,s,hs,rfl⟩ := hp
  have hsub : G.orbit x '' U ⊆ fibre a b B x := by
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨hm hr,ha x hx U ho hc h₀ hm r hr,hb x hx U ho hc h₀ hm r hr⟩
  exact (hc.image _ (orbit_cont hg x).continuousOn).subset_connectedComponentIn
    (show x ∈ G.orbit x '' U from ⟨0,h₀,G.orbit_zero x⟩)
    hsub (mem_image_of_mem _ hs)

lemma Chart.along (h : Chart B a b) (hg : G.Admissible B)
    (ha : Kills B G.linear G.angular a) (hb : Kills B G.linear G.angular b)
    (hx : x ∈ B) :
    ∀ᶠ y in 𝓝 x, a y = a x → b y = b x → Piece B G x y := by
  obtain ⟨i,hi⟩ := regular_coordinate (h.reg _ hx)
  let c := fun v : Point => v i
  have hc : ContDiffAt ℝ 2 c x := by unfold c;fun_prop
  obtain ⟨f,_,_,hl,_⟩ := chart_inverse (h.left _ hx) (h.right _ hx) hc hi
  have hv : G.velocity x i ≠ 0 := by
    intro he
    apply hg.free hx
    apply perpendicular_triple hi
    · exact (dotProduct_comm _ _).trans (ha _ hx)
    · exact (dotProduct_comm _ _).trans (hb _ hx)
    rw [apply_grad]
    simpa using he
  let R := fun s => G.orbit x s i
  have hR : HasStrictDerivAt R (G.velocity x i) 0 := by
    let D := fun r => G.velocity (G.orbit x r) i
    have he : D 0 = G.velocity x i := by simp [D]
    rw [← he]
    apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := D)
    · exact Eventually.of_forall fun s => hasDerivAt_pi.mp (hg.path x s) i
    have hd : ContinuousAt G.velocity (G.orbit x 0) :=
      (anaMotion G.linear G.angular _).continuousAt
    exact (continuous_apply i).continuousAt.comp (hd.comp (orbit_cont hg x).continuousAt)
  have hm : Tendsto (G.orbit x) (𝓝 0) (𝓝 x) := by
    simpa using (orbit_cont hg x).continuousAt (x := (0:ℝ)) |>.tendsto
  obtain ⟨l,r,h₀,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hm.eventually ((h.dom.eventually_mem hx).and hl))
  have hsub : MapsTo (G.orbit x) (Ioo l r) B := fun _ hs => (h₁ hs).1
  have him : R '' Ioo l r ∈ 𝓝 (x i) := by
    have he : R 0 = x i := by simp [R]
    rw [← he,← hR.map_nhds_eq hv]
    exact image_mem_map (isOpen_Ioo.mem_nhds h₀)
  have hfa := invariant_of_kills hg (fun _ hy => (h.left _ hy).differentiableAt (by decide)) ha
  have hfb := invariant_of_kills hg (fun _ hy => (h.right _ hy).differentiableAt (by decide)) hb
  filter_upwards [hl,(continuous_apply i).continuousAt him] with y hy hy' ea eb
  obtain ⟨s,hs,hs'⟩ := hy'
  refine ⟨Ioo l r,isOpen_Ioo,isPreconnected_Ioo,h₀,hsub,s,hs,?_⟩
  have eq : tripleMap a b c (G.orbit x s) = tripleMap a b c y := by
    rw [tripleMap,tripleMap,ea,eb,hfa x hx _ isOpen_Ioo isPreconnected_Ioo h₀ hsub s hs,
      hfb x hx _ isOpen_Ioo isPreconnected_Ioo h₀ hsub s hs,show c (G.orbit x s) = c y from hs']
  exact (h₁ hs).2.symm.trans ((congrArg f eq).trans hy)


theorem Chart.orbit_arc (h : Chart B a b) (hg : G.Admissible B)
    (ha : Kills B G.linear G.angular a) (hb : Kills B G.linear G.angular b)
    (hp : p ∈ B) (y : Point) :
    y ∈ arc a b B p ↔ Piece B G p y := by
  have hfa := invariant_of_kills hg (fun _ hy => (h.left _ hy).differentiableAt (by decide)) ha
  have hfb := invariant_of_kills hg (fun _ hy => (h.right _ hy).differentiableAt (by decide)) hb
  refine ⟨?_,fun hy => hy.mem_arc hg hfa hfb hp⟩
  have h₀ : Piece B G p p := (h.along hg ha hb hp).self_of_nhds rfl rfl
  have step (x) (hx : x ∈ arc a b B p) :
      ∀ᶠ z in 𝓝[arc a b B p] x, Piece B G p x ↔ Piece B G p z := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (h.along hg ha hb (on_arc hx).1)] with z hz hz'
    rw [arc_eq hx] at hz
    have he := hz' (on_arc hz).2.1 (on_arc hz).2.2
    exact ⟨fun e => Piece.trans hg e he,fun e => Piece.trans hg e (Piece.symm hg he)⟩
  exact propagate (P := Piece B G p) isPreconnected_connectedComponentIn step
    (mem_arc a b hp) h₀ y

/-- In the rank-one regime the actual arcs are precisely the connected
pieces of the orbits of a single free translation, rotation or screw.
The criterion involves only the original labels, which may be merely C². -/
theorem System.orbit_iff (h : System B I a b u) (hn : B.Nonempty) :
    (∀ x ∈ B, arcRank a b B x = 1) ↔
    ∃ G : Generator, G.Admissible B ∧
      ∀ x ∈ B, ∀ y, y ∈ arc a b B x ↔ Piece B G x y := by
  constructor
  · intro hm
    obtain ⟨G,hg,ha,hb,_⟩ := (h.generator hn).mp hm
    exact ⟨G,hg,fun _ hx => h.toChart.orbit_arc hg ha hb hx⟩
  rintro ⟨G,hg,he⟩
  apply (h.one_iff hn).mpr
  refine ⟨G.linear,G.angular,fun _ hx => hg.free hx,h.kills_iff.mp ?_⟩
  intro t ht
  apply (Generator.invariant_iff hg h.dom (h.analytic t ht)).mp
  intro x hx J ho hc h₀ hJ r hr
  exact h.basic t ht x hx _ ((he _ hx _).mpr ⟨J,ho,hc,h₀,hJ,r,hr,rfl⟩)
    x (mem_arc a b hx)

end Snapshot
end Heat.Flows
