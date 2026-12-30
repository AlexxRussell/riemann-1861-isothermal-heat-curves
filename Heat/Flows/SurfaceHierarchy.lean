module

public import Heat.Flows.SnapshotWhole
public import Heat.Flows.SnapshotRegimes
public import Heat.Flows.Separation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Snapshot
open Heat.Helmholtz Quadratic

variable {B U : Set Point} {a b f g : Scalar} {x y z p : Point} {H : Point → Point → Prop}

/-- The equivalence class of `x` inside `B` under a fibre relation `H`. -/
def classOf (H : Point → Point → Prop) (B : Set Point) (x : Point) : Set Point :=
  {y ∈ B | H x y}

/-- The maximal line-compatibility relation `E_line` along connected
arcs when the generic arc rank is two. -/
def ELine (a b : Scalar) (B : Set Point) (x y : Point) : Prop :=
  y ∈ fibre a b B x ∧ ∀ z ∈ arc a b B x, first a b z ⨯₃ (gram a b y - gram a b z) = 0

lemma rankOn_le_two_iff (hp : p ∈ U) :
    rankOn a b U ≤ 2 ↔
      ∀ y ∈ U, ∀ z ∈ U, (gram a b y - gram a b p) ⨯₃ (gram a b z - gram a b p) = 0 := by
  constructor
  · intro hr y hy z hz
    by_contra hn
    have h3 := three_le_rankOn hp hy hz hn
    omega
  intro hc
  by_cases hv : ∃ y ∈ U, gram a b y ≠ gram a b p
  · obtain ⟨y,hy,hne⟩ := hv
    exact rankOn_le_two hp (sub_ne_zero.mpr hne)
      (fun z hz => parallel (hc y hy z hz) (sub_ne_zero.mpr hne))
  push Not at hv
  rw [rankOn_one (fun y hy z hz => (hv y hy).trans (hv z hz).symm)]
  decide

/-- When every arc has rank two, a relation `H` between `H_0` (connected
arcs) and full fibres has class rank at most two everywhere if and only
if `H ⊆ E_line`. -/
theorem line_class_iff (hr : ∀ x ∈ B, RegularArc a b B x)
    (hm : ∀ x ∈ B, arcRank a b B x = 2)
    (hlo : ∀ x ∈ B, arc a b B x ⊆ classOf H B x)
    (hhi : ∀ x ∈ B, classOf H B x ⊆ fibre a b B x) :
    (∀ x ∈ B, rankOn a b (classOf H B x) ≤ 2) ↔
      ∀ x ∈ B, ∀ y ∈ classOf H B x, ELine a b B x y := by
  constructor
  · intro hrank x hx y hy
    refine ⟨hhi x hx hy,fun z hz => ?_⟩
    have hzB : z ∈ B := (on_arc hz).1
    have hzm : z ∈ classOf H B x := hlo x hx hz
    have hcz := (rankOn_le_two_iff hzm).mp (hrank x hx)
    obtain ⟨w,hw,hne⟩ := ((rank_two_test (mem_arc a b hzB)).mp (hm z hzB)).1
    have hw' : w ∈ arc a b B x := by rwa [arc_eq hz]
    have hwm : w ∈ classOf H B x := hlo x hx hw'
    obtain ⟨r,hr_eq⟩ := first_parallel (hr z hzB) (hm z hzB) (mem_arc a b hzB) hw hne
    rw [← hr_eq,map_smul,LinearMap.smul_apply,hcz w hwm y hy,smul_zero]
  intro hline x hx
  have hxB := hr x hx
  obtain ⟨w,hw,hn⟩ : ∃ w ∈ arc a b B x, first a b w ≠ 0 := by
    by_contra! hh
    have h1 := hxB.rank_one hh
    have h2 := hm x hx
    omega
  have hwm : w ∈ classOf H B x := hlo x hx hw
  apply (rankOn_le_two_iff hwm).mpr
  intro y hy z hz
  obtain ⟨c₁,hc₁⟩ := parallel ((hline x hx y hy).2 w hw) hn
  obtain ⟨c₂,hc₂⟩ := parallel ((hline x hx z hz).2 w hw) hn
  simp only [hc₁,hc₂,map_smul,LinearMap.smul_apply,cross_self,smul_zero]

/-- When every arc has rank one, the arc-class rank is identically one
and a reflexive relation `H` has class rank at most two everywhere if and
only if no `H`-class contains a noncollinear Gram triple. -/
theorem orbit_class_iff (hm : ∀ x ∈ B, arcRank a b B x = 1)
    (hrefl : ∀ x ∈ B, H x x) :
    (∀ x ∈ B, rankOn a b (arc a b B x) = 1) ∧
    ((∀ x ∈ B, rankOn a b (classOf H B x) ≤ 2) ↔
      ¬ ∃ x ∈ B, ∃ y ∈ classOf H B x, ∃ z ∈ classOf H B x,
        (gram a b y - gram a b x) ⨯₃ (gram a b z - gram a b x) ≠ 0) := by
  refine ⟨hm,?_⟩
  constructor
  · rintro hrank ⟨x,hx,y,hy,z,hz,hne⟩
    exact hne ((rankOn_le_two_iff (show x ∈ classOf H B x from ⟨hx,hrefl x hx⟩)).mp
      (hrank x hx) y hy z hz)
  intro hno x hx
  apply (rankOn_le_two_iff (show x ∈ classOf H B x from ⟨hx,hrefl x hx⟩)).mpr
  intro y hy z hz
  by_contra hne
  exact hno ⟨x,hx,y,hy,z,hz,hne⟩

/-- Under a regular `C²` label change depending on full fibres, the
rank of every intermediate class `S ⊆ fibre a b B x` is preserved. -/
theorem Chart.class_rank_change (h : Chart B a b)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ B, ContDiffAt ℝ 2 g y)
    (hF : basicOnFibres a b B f) (hG : basicOnFibres a b B g)
    {S : Set Point} (hp : p ∈ S) (hsub : S ⊆ fibre a b B p) (hr : regular f g p) :
    rankOn f g S = rankOn a b S := by
  have hpB : p ∈ B := (hsub hp).1
  obtain ⟨r₁,s₁,h₁⟩ := h.fibre_gradient hf hF p
  obtain ⟨r₂,s₂,h₂⟩ := h.fibre_gradient hg hG p
  have hn := ((regular_transform (h₁ _ (hsub hp)) (h₂ _ (hsub hp))).mp hr).1
  exact rank_transform hn (fun y hy => h₁ y (hsub hy)) (fun y hy => h₂ y (hsub hy))

/-- Local equivalence of labels (connected-arc rank one everywhere) does
not imply preservation of full-fibre rank across disconnected components.
In fact, no regular `C²` label change depending on full fibres of
`Separation` can equalize `globalRank` with `arcRank` at `p₀`. -/
theorem local_vs_global_gap :
    (∀ x ∈ Separation.D, regular Separation.a Separation.b x ∧
      arcRank Separation.a Separation.b Separation.D x = 1) ∧
    Separation.p₀ ∈ Separation.D ∧ Separation.p₂ ∈ Separation.D ∧
    globalRank Separation.a Separation.b Separation.D Separation.p₀ = 2 ∧
    globalRank Separation.a Separation.b Separation.D Separation.p₂ = 1 ∧
    ∀ f g : Scalar,
      (∀ y ∈ Separation.D, ContDiffAt ℝ 2 f y) →
      (∀ y ∈ Separation.D, ContDiffAt ℝ 2 g y) →
      basicOnFibres Separation.a Separation.b Separation.D f →
      basicOnFibres Separation.a Separation.b Separation.D g →
      regular f g Separation.p₀ →
      rankOn f g (fibre Separation.a Separation.b Separation.D Separation.p₀) = 2 := by
  refine ⟨fun x hx => ⟨Separation.submersion hx,Separation.local_one x⟩,
    Separation.p₀_mem,Separation.p₂_mem,Separation.rank_gap.2,Separation.second_rank,?_⟩
  intro f g hf hg hF hG hreg
  have hch : Chart Separation.D Separation.a Separation.b :=
    ⟨open_ball _ _,fun y _ => (by unfold Separation.a; fun_prop : ContDiff ℝ 2 Separation.a).contDiffAt,
      fun y _ => (by unfold Separation.b; fun_prop : ContDiff ℝ 2 Separation.b).contDiffAt,
      fun _ hy => Separation.submersion hy⟩
  rw [(hch.global_change hf hg hF hG Separation.p₀_mem hreg).1,Separation.rank_gap.2]

/-- Local plaque-transport property of a fibre relation `H` on `B`:
every pair `(x, y)` with `y ∈ classOf H B x` extends locally to a
continuous section `σ` with `σ x = y` and `σ x' ∈ classOf H B x'` near `x`. -/
def PlaqueTransport (H : Point → Point → Prop) (B : Set Point) : Prop :=
  ∀ x ∈ B, ∀ y ∈ classOf H B x,
    ∃ σ : Point → Point, σ x = y ∧ ContinuousAt σ x ∧
      ∀ᶠ x' in 𝓝 x, σ x' ∈ classOf H B x'

private lemma first_ne_exists_diff (h : Chart B a b) (hz : z ∈ B)
    (hn : first a b z ≠ 0) :
    ∃ w ∈ arc a b B z, gram a b w ≠ gram a b z := by
  by_contra! hh
  have hc := h.Z_congr hz (gram_differentiable (h.left _ hz) (h.right _ hz))
    (differentiableAt_const (gram a b z)) hh
  have hzero : Z a b (fun _ => gram a b z) z = 0 := by
    simp [Z]
  exact hn (hc.trans hzero)

/-- Generic `m_arc = 2` version of `thm:surfaces(3)`: when `H` lies
between connected arcs (`H_0`) and full fibres with local plaque
transport, `arcRank ≤ 2` everywhere, and `arcRank = 2` holds on an open
dense subset of `B`, every `H`-class has rank at most two iff
`H ⊆ E_line`. -/
theorem line_class_generic_iff (h : Chart B a b)
    (hr : ∀ x ∈ B, RegularArc a b B x)
    (hle : ∀ x ∈ B, arcRank a b B x ≤ 2)
    (hgen : Generic B (fun x => arcRank a b B x = 2))
    (hlo : ∀ x ∈ B, arc a b B x ⊆ classOf H B x)
    (hhi : ∀ x ∈ B, classOf H B x ⊆ fibre a b B x)
    (hpl : PlaqueTransport H B) :
    (∀ x ∈ B, rankOn a b (classOf H B x) ≤ 2) ↔
      ∀ x ∈ B, ∀ y ∈ classOf H B x, ELine a b B x y := by
  constructor
  · intro hrank x hx y hy
    refine ⟨hhi x hx hy,fun z hz => ?_⟩
    by_cases hn : first a b z = 0
    · rw [hn,map_zero,LinearMap.zero_apply]
    have hzB : z ∈ B := (on_arc hz).1
    obtain ⟨w,hw,hne⟩ := first_ne_exists_diff h hzB hn
    have hmz : arcRank a b B z = 2 :=
      le_antisymm (hle z hzB) (two_le_rankOn (mem_arc a b hzB) hw hne)
    have hzm : z ∈ classOf H B x := hlo x hx hz
    have hwm : w ∈ classOf H B x := hlo x hx (by rwa [arc_eq hz])
    have hcz := (rankOn_le_two_iff hzm).mp (hrank x hx)
    obtain ⟨r,hr_eq⟩ := first_parallel (hr z hzB) hmz (mem_arc a b hzB) hw hne
    rw [← hr_eq,map_smul,LinearMap.smul_apply,hcz w hwm y hy,smul_zero]
  intro hline x hx
  apply (rankOn_le_two_iff (hlo x hx (mem_arc a b hx))).mpr
  intro y hy z hz
  obtain ⟨σy,hσyx,hσyc,hσym⟩ := hpl x hx y hy
  obtain ⟨σz,hσzx,hσzc,hσzm⟩ := hpl x hx z hz
  obtain ⟨U,hUo,hUB,hcl,hU2⟩ := hgen
  let F : Point → Point := fun w =>
    (gram a b (σy w) - gram a b w) ⨯₃ (gram a b (σz w) - gram a b w)
  have hF_cont : ContinuousAt F x := by
    have hgy : ContinuousAt (fun w => gram a b (σy w) - gram a b w) x :=
      ((h.gram_cont (by rw [hσyx]; exact (hhi x hx hy).1)).comp hσyc).sub (h.gram_cont hx)
    have hgz : ContinuousAt (fun w => gram a b (σz w) - gram a b w) x :=
      ((h.gram_cont (by rw [hσzx]; exact (hhi x hx hz).1)).comp hσzc).sub (h.gram_cont hx)
    have hc (i : Fin 3) : ContinuousAt (fun w => F w i) x := by
      have hyi := continuousAt_pi.mp hgy
      have hzi := continuousAt_pi.mp hgz
      fin_cases i
      · exact ((hyi 1).mul (hzi 2)).sub ((hyi 2).mul (hzi 1))
      · exact ((hyi 2).mul (hzi 0)).sub ((hyi 0).mul (hzi 2))
      · exact ((hyi 0).mul (hzi 1)).sub ((hyi 1).mul (hzi 0))
    exact continuousAt_pi.mpr hc
  by_contra hne
  have hev : ∀ᶠ w in 𝓝 x, w ∈ {w | F w ≠ 0 ∧ σy w ∈ classOf H B w ∧ σz w ∈ classOf H B w} :=
    (hF_cont.eventually_ne (show F x ≠ 0 by simpa [F,hσyx,hσzx] using hne)).and (hσym.and hσzm)
  obtain ⟨W,hWsub,hWo,hxW⟩ := mem_nhds_iff.mp hev
  obtain ⟨x',hx'W,hx'U⟩ := mem_closure_iff.mp (hcl hx) W hWo hxW
  obtain ⟨hFx',hym',hzm'⟩ := hWsub hx'W
  have hx'B : x' ∈ B := hUB hx'U
  obtain ⟨w,hw,hw_ne⟩ : ∃ w ∈ arc a b B x', first a b w ≠ 0 := by
    by_contra! hh
    have h1 := (hr x' hx'B).rank_one hh
    have h2 := hU2 x' hx'U
    omega
  obtain ⟨c₁,hc₁⟩ := parallel ((hline x' hx'B (σy x') hym').2 w hw) hw_ne
  obtain ⟨c₂,hc₂⟩ := parallel ((hline x' hx'B (σz x') hzm').2 w hw) hw_ne
  obtain ⟨c₀,hc₀⟩ := parallel ((hline x' hx'B x' (hlo x' hx'B (mem_arc a b hx'B))).2 w hw) hw_ne
  apply hFx'
  change (gram a b (σy x') - gram a b x') ⨯₃ (gram a b (σz x') - gram a b x') = 0
  have he1 : gram a b (σy x') - gram a b x' = (c₁ - c₀) • first a b w := by
    rw [show gram a b (σy x') - gram a b x' =
      (gram a b (σy x') - gram a b w) - (gram a b x' - gram a b w) by abel,
      hc₁,hc₀,sub_smul]
  have he2 : gram a b (σz x') - gram a b x' = (c₂ - c₀) • first a b w := by
    rw [show gram a b (σz x') - gram a b x' =
      (gram a b (σz x') - gram a b w) - (gram a b x' - gram a b w) by abel,
      hc₂,hc₀,sub_smul]
  simp only [he1,he2,map_smul,LinearMap.smul_apply,cross_self,smul_zero]

end Snapshot
end Heat.Flows
