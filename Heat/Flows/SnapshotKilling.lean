module

public import Heat.Helmholtz.Orbits
public import Heat.Flows.SnapshotAffine

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

lemma analytic_lap (h : AnalyticAt ℝ f p) : AnalyticAt ℝ (laplacian f) p := by
  have hh (i) : AnalyticAt ℝ (coordinate i (coordinate i f)) p :=
    anaCoord (anaGrad (anaCoord (anaGrad h) i)) i
  exact ((hh 0).add (hh 1)).add (hh 2)

variable {t s : ℝ}

lemma System.basic_Z (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hr : regular (u t) (u s) p)
    (ha : AnalyticAt ℝ f p) (hf : basicOnArcs a b B f) :
    Z (u t) (u s) f p = 0 := by
  apply Z_of_arc_constant h.dom hp (h.analytic t ht p hp) (h.analytic s hs p hp) ha
  rw [← (h.change ht hs hp hr).1]
  exact fun x hx => hf p hp _ hx p (mem_arc a b hp)

lemma System.basic_pair (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hr : regular (u t) (u s) p)
    (hm : pairRank B (u t) (u s) = 1) : BasicPair (u t) (u s) p := by
  have hf := h.analytic _ ht
  have hg := h.analytic _ hs
  refine ⟨hf p hp,hg p hp,hr,?_⟩
  have he := (anaTangent (hf p hp) (hg p hp)).continuousAt.eventually_ne
    (show tangent (u t) (u s) p ≠ 0 from hr)
  filter_upwards [h.dom.mem_nhds hp,he] with x hx hx'
  exact ⟨pair_one_iff.mp hm x hx,
    h.basic_Z ht hs hx hx' (analytic_lap (hf x hx)) (h.basic_lap ht),
    h.basic_Z ht hs hx hx' (analytic_lap (hg x hx)) (h.basic_lap hs)⟩

lemma System.killing_germ (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hr : regular (u t) (u s) p)
    (hm : pairRank B (u t) (u s) = 1) :
    ∃ d w : Point, (d ≠ 0 ∨ w ≠ 0) ∧
      ∀ f, AnalyticOnNhd ℝ f B → basicOnArcs a b B f → Kills B d w f := by
  obtain ⟨d,w,hn,hk⟩ := (h.basic_pair ht hs hp hr hm).global_motion h.conn hp
  have he := (anaTangent (h.analytic t ht p hp) (h.analytic s hs p hp)).continuousAt.eventually_ne
    (show tangent (u t) (u s) p ≠ 0 from hr)
  refine ⟨d,w,hn,fun f hf hb => hk f hf ?_⟩
  filter_upwards [h.dom.mem_nhds hp,he] with x hx hx'
  exact h.basic_Z ht hs hx hx' (hf x hx) hb

variable {d w : Point}

lemma System.free (h : System B I a b u) (hn : d ≠ 0 ∨ w ≠ 0)
    (hk : ∀ t ∈ I, Kills B d w (u t)) :
    ∀ x ∈ B, motion d w x ≠ 0 := by
  intro x hx he
  have hw : w ≠ 0 := by
    intro hh
    have hd : d = 0 := by simpa [motion,hh] using he
    exact hn.elim (fun h => h hd) (fun h => h hh)
  have aux (r) (hr : r ∈ I) : ∃ k : ℝ, gradient (u r) x = k • w := by
    have hh := (hk r hr).transport h.dom hx (h.analytic r hr x hx)
    rw [he,show D 0 (gradient (u r)) x = 0 from map_zero _] at hh
    exact parallel hh.symm hw
  exact no_span_line hw aux (h.spans x hx)


lemma Chart.kills (h : Chart B a b) (ha : Kills B d w a) (hb : Kills B d w b)
    (hf : ∀ x ∈ B, ContDiffAt ℝ 2 f x) (h₀ : basicOnArcs a b B f) :
    Kills B d w f := by
  intro y hy
  obtain ⟨r,s,he⟩ := h.gradient_germ hf h₀ hy
  rw [he.self_of_nhds rfl rfl,dotProduct_add,dotProduct_smul,dotProduct_smul,ha _ hy,hb _ hy,
    smul_zero,smul_zero,add_zero]

lemma System.kills_iff (h : System B I a b u) :
    (∀ t ∈ I, Kills B d w (u t)) ↔ Kills B d w a ∧ Kills B d w b := by
  refine ⟨fun H => ?_,fun H _ ht => h.toChart.kills H.1 H.2 (h.smooth ht) (h.basic _ ht)⟩
  have hh (y) (hy : y ∈ B) :
      motion d w y ⬝ᵥ gradient a y = 0 ∧ motion d w y ⬝ᵥ gradient b y = 0 := by
    obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans y hy)
    obtain ⟨r,v,hf⟩ := h.toChart.gradient_germ (h.smooth ht) (h.basic _ ht) hy
    obtain ⟨j,k,hg⟩ := h.toChart.gradient_germ (h.smooth hs) (h.basic _ hs) hy
    have h₁ := hf.self_of_nhds rfl rfl
    have h₂ := hg.self_of_nhds rfl rfl
    have hn := ((regular_transform h₁ h₂).mp hr).1
    have hu := H _ ht _ hy
    have hv := H _ hs _ hy
    rw [h₁,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hu
    rw [h₂,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hv
    constructor
    · apply mul_left_cancel₀ hn
      linear_combination k*hu-v*hv
    · apply mul_left_cancel₀ hn
      linear_combination r*hv-j*hu
  exact ⟨fun _ hy => (hh _ hy).1,fun _ hy => (hh _ hy).2⟩

theorem System.one_iff (h : System B I a b u) (hn : B.Nonempty) :
    (∀ x ∈ B, arcRank a b B x = 1) ↔
      ∃ d w : Point, (∀ x ∈ B, motion d w x ≠ 0) ∧ Kills B d w a ∧ Kills B d w b := by
  constructor
  · intro hm
    obtain ⟨p,hp⟩ := hn
    obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans p hp)
    obtain ⟨y,hy,_,hy'⟩ := (h.stratum ht hs ⟨p,hp,hr⟩).witness ⟨p,hp⟩
    obtain ⟨d,w,hd,hk⟩ := h.killing_germ ht hs hp hr (hy'.symm.trans (hm y hy))
    have hh (t) (ht : t ∈ I) := hk _ (h.analytic t ht) (h.basic t ht)
    exact ⟨d,w,h.free hd hh,h.kills_iff.mp hh⟩
  rintro ⟨d,w,hm,ha,hb⟩ x hx
  have hk := (h.kills_iff (d := d) (w := w)).mpr ⟨ha,hb⟩
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans x hx)
  obtain ⟨_,he,hh⟩ := h.change ht hs hx hr
  rw [he]
  apply hh.rank_one
  intro y hy
  have hy' := (on_arc hy).1
  have hz : motion d w y ⨯₃ tangent (u t) (u s) y = 0 := by
    unfold tangent
    rw [cross_cross_eq_smul_sub_smul',hk _ hs y hy',dotProduct_comm,hk _ ht y hy',
      zero_smul,zero_smul,sub_zero]
  obtain ⟨r,hr'⟩ := parallel hz (hm _ hy')
  have hg := (hk _ ht).gram (hk _ hs) h.dom hy' (h.analytic t ht y hy') (h.analytic s hs y hy')
  change D (tangent (u t) (u s) y) (gram (u t) (u s)) y = 0
  rw [hr',D_vec_smul,hg,smul_zero]


lemma invariant_of_kills {G : Generator} (hg : G.Admissible B)
    (hf : ∀ y ∈ B, DifferentiableAt ℝ f y) (hk : Kills B G.linear G.angular f) :
    G.Invariant B f := by
  intro y _ J hj hc ht hm s hs
  have hd (r) (hr : r ∈ J) : HasDerivAt (f ∘ G.orbit y) 0 r := by
    apply ((hf _ (hm hr)).hasFDerivAt.comp_hasDerivAt r (hg.path y r)).congr_deriv
    rw [derivative_dot (hf _ (hm hr)),dotProduct_comm]
    exact hk _ (hm hr)
  simpa using constant_on_interval hj hc hd s hs 0 ht

theorem System.generator (h : System B I a b u) (hn : B.Nonempty) :
    (∀ x ∈ B, arcRank a b B x = 1) ↔
    ∃ G : Generator, G.Admissible B ∧ Kills B G.linear G.angular a ∧
      Kills B G.linear G.angular b ∧ G.Invariant B a ∧ G.Invariant B b ∧
      ∀ t ∈ I, G.Invariant B (u t) := by
  rw [h.one_iff hn]
  constructor
  · rintro ⟨d,w,hm,ha,hb⟩
    obtain ⟨G,hg,r,_,he⟩ := Generator.of_motion hm hn
    have aux {f : Scalar} (hf : Kills B d w f) : Kills B G.linear G.angular f := by
      intro x hx
      change G.velocity x ⬝ᵥ _ = 0
      rw [he,smul_dotProduct,hf _ hx,smul_zero]
    refine ⟨G,hg,aux ha,aux hb,
      invariant_of_kills hg (fun _ hx => (h.left _ hx).differentiableAt (by decide)) (aux ha),
      invariant_of_kills hg (fun _ hx => (h.right _ hx).differentiableAt (by decide)) (aux hb),?_⟩
    exact fun t ht => (Generator.invariant_iff hg h.dom (h.analytic t ht)).mpr
      (aux (h.kills_iff.mpr ⟨ha,hb⟩ _ ht))
  rintro ⟨G,hg,ha,hb,_⟩
  exact ⟨G.linear,G.angular,fun _ hx => hg.free hx,ha,hb⟩

end Snapshot
end Heat.Flows
