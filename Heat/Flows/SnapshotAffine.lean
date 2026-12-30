module

public import Heat.Flows.SnapshotSystem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

lemma arc_subset (h : U ⊆ B) (hp : p ∈ U) :
    arc a b U p ⊆ arc a b B p := by
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_arc a b hp)
  intro y hy
  exact ⟨h (on_arc hy).1,(on_arc hy).2⟩

variable {t s : ℝ}

theorem System.basic_change (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hU : U ⊆ B) (hr : ∀ y ∈ U, regular (u t) (u s) y)
    {V : Type*} {w : Point → V} (hw : basicOnArcs a b B w) :
    basicOnArcs (u t) (u s) U w := by
  intro z hz y hy x hx
  have hh : arc (u t) (u s) U z ⊆ arc a b B z := by
    rw [(h.change ht hs (hU hz) (hr z hz)).1]
    exact arc_subset hU hz
  exact hw z (hU hz) y (hh hy) x (hh hx)

theorem System.basic_lap (h : System B I a b u) (ht : t ∈ I) :
    basicOnArcs a b B (laplacian (u t)) :=
  lap_basic h.time h.heat.heat h.basic ht

theorem System.basic_drift (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I) :
    basicOnArcs a b B (drift (u t) (u s)) :=
  fun z hz x hx y hy => pair_eq_iff.mpr
    ⟨h.basic_lap ht z hz x hx y hy,h.basic_lap hs z hz x hx y hy⟩

def AffineSpace (B : Set Point) (a b c : Scalar) : Prop :=
  ∃ r s d : ℝ, ∀ x ∈ B, c x = r * a x + s * b x + d

/-- At a mark with nonzero determinant of the first three Gram jets,
any local basic heat profile has zero spatial Hessian. Analytic
continuation then fixes the affine formula on the entire domain. -/
theorem System.affine_at (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hv : volume (u t) (u s) p ≠ 0)
    (hc : AnalyticOnNhd ℝ c B) (hb : basicOnArcs a b B c)
    (hl : basicOnArcs a b B (laplacian c)) :
    AffineSpace B (u t) (u s) c := by
  have hf := h.analytic t ht
  have hg := h.analytic s hs
  have hn := (anaVolume (hf p hp) (hg p hp)).continuousAt.eventually_ne hv
  obtain ⟨V,ho,_,hp',hV⟩ := neighborhood_ball ((h.dom.eventually_mem hp).and hn)
  have hsub : V ⊆ B := fun y hy => (hV y hy).1
  have hr (x) (hx : x ∈ V) : regular (u t) (u s) x :=
    first_regular (wedge_first (volume_wedge (hV x hx).2))
  obtain ⟨F,hF,he⟩ := local_profile ho hp' (hf p hp).contDiffAt (hg p hp).contDiffAt
    (hr p hp') (hc p hp).contDiffAt (h.basic_change ht hs hsub hr hb)
  have hd := (pair_continuous (hf p hp).continuousAt (hg p hp).continuousAt).eventually
    (hF.eventually (by decide))
  obtain ⟨W,hW,hk,hp'',hw⟩ := neighborhood_ball ((ho.eventually_mem hp').and (hd.and he))
  have hWB : W ⊆ B := fun x hx => hsub (hw x hx).1
  have hr' (x) (hx : x ∈ W) := hr x (hw x hx).1
  have hf' := hf.mono hWB
  have hg' := hg.mono hWB
  have eq : EqOn c (F ∘ pair (u t) (u s)) W := fun _ hx => (hw _ hx).2.2
  have heq (x) (hx : x ∈ W) := lap_congr (eq.eventuallyEq_of_mem (hW.mem_nhds hx))
  have hm : basicOnArcs (u t) (u s) W (laplacian (F ∘ pair (u t) (u s))) := by
    intro z hz x hx y hy
    rw [← heq _ (on_arc hx).1,← heq _ (on_arc hy).1]
    exact h.basic_change ht hs hWB hr' hl z hz x hx y hy
  have hh (x) (hx : x ∈ W) := four_of_volume hW hf' hg' (mem_arc _ _ hx)
    (hV _ (hw x hx).1).2
  obtain ⟨r,v,d,h₀⟩ := affine_of_rank_four (F := F) hW hk
    (fun _ hx => (hf' _ hx).contDiffAt) (fun _ hx => (hg' _ hx).contDiffAt)
    (fun _ hx => (hw _ hx).2.1) (h.basic_change ht hs hWB hr' (h.basic_drift ht hs))
    hm (fun _ hx => subset_closure ⟨hx,hh _ hx⟩)
  have hA : AnalyticOnNhd ℝ (fun y => r*u t y + v*u s y + d) B :=
    fun y hy => ((analyticAt_const.mul (hf y hy)).add
      (analyticAt_const.mul (hg y hy))).add analyticAt_const
  have eh : c =ᶠ[𝓝 p] (fun y => r*u t y + v*u s y + d) :=
    (hW.eventually_mem hp'').mono fun _ hx => (eq hx).trans (h₀ _ hx)
  exact ⟨r,v,d,fun _ hx => hc.eqOn_of_preconnected_of_eventuallyEq hA h.conn hp eh hx⟩


def Maximal (B : Set Point) (a b : Scalar) := ∃ x ∈ B, arcRank a b B x = 4

/-- The intrinsic spatial space at maximal rank. A member and its
Laplacian are both constant on each connected fibre component. -/
def Space (B : Set Point) (a b c : Scalar) :=
  AnalyticOnNhd ℝ c B ∧ basicOnArcs a b B c ∧ basicOnArcs a b B (laplacian c)

lemma System.slice (h : System B I a b u) (ht : t ∈ I) : Space B a b (u t) :=
  ⟨h.analytic t ht,h.basic t ht,h.basic_lap ht⟩

theorem System.volume_mark (h : System B I a b u) (hmax : Maximal B a b)
    (ht : t ∈ I) (hs : s ∈ I) (ha : Active B (u t) (u s)) :
    HasNonzero B (volume (u t) (u s)) := by
  obtain ⟨x,hx,hr⟩ := hmax
  obtain ⟨m,⟨_,hm,hG,_,he⟩,_⟩ := h.generic ⟨x,hx⟩
  have hh : 4 ≤ m := hr ▸ hG.2 (mem_image_of_mem _ hx)
  have heq := he t ht s hs ha
  by_contra hn
  rw [pairRank,ite_eq_right hn] at heq
  split_ifs at heq <;> omega

lemma System.space_affine (h : System B I a b u) (hmax : Maximal B a b)
    (ht : t ∈ I) (hs : s ∈ I) (ha : Active B (u t) (u s)) :
    Space B a b c ↔ AffineSpace B (u t) (u s) c := by
  constructor
  · rintro ⟨hc,hb,hl⟩
    obtain ⟨y,hy,hn⟩ := h.volume_mark hmax ht hs ha
    exact h.affine_at ht hs hy hn hc hb hl
  rintro ⟨r,v,d,he⟩
  have E (x) (hx : x ∈ B) :
      c =ᶠ[𝓝 x] fun y => r*u t y + v*u s y + d :=
    (h.dom.eventually_mem hx).mono he
  have hl (x) (hx : x ∈ B) :
      laplacian c x = r*laplacian (u t) x + v*laplacian (u s) x :=
    (lap_congr (E _ hx)).trans (lap_affine (h.smooth ht _ hx) (h.smooth hs _ hx) r v d)
  refine ⟨fun y hy => (((analyticAt_const.mul (h.analytic _ ht y hy)).add
    (analyticAt_const.mul (h.analytic _ hs y hy))).add analyticAt_const).congr (E y hy).symm,
    ?_,?_⟩
  · intro z hz x hx y hy
    rw [he _ (on_arc hx).1,he _ (on_arc hy).1,h.basic t ht z hz _ hx _ hy,
      h.basic s hs z hz _ hx _ hy]
  intro z hz x hx y hy
  rw [hl _ (on_arc hx).1,hl _ (on_arc hy).1,h.basic_lap ht z hz _ hx _ hy,
    h.basic_lap hs z hz _ hx _ hy]

/-- Two snapshots independent anywhere become a global regular pair.
The affine span of them and the constant function is the whole
intrinsic space, including all temperature snapshots. -/
theorem System.rigidity (h : System B I a b u) (hmax : Maximal B a b)
    (ht : t ∈ I) (hs : s ∈ I) (ha : Active B (u t) (u s)) :
    (∀ x ∈ B, regular (u t) (u s) x ∧ arc a b B x = arc (u t) (u s) B x ∧
      arcRank a b B x = arcRank (u t) (u s) B x) ∧
    (∀ c, Space B a b c ↔ AffineSpace B (u t) (u s) c) ∧
    ∀ w ∈ I, AffineSpace B (u t) (u s) (u w) := by
  have H := fun c => h.space_affine (c := c) hmax ht hs ha
  have hh (w) (hw : w ∈ I) := (H _).mp (h.slice hw)
  refine ⟨?_,H,hh⟩
  intro x hx
  have he (w) (hw : w ∈ I) : ∃ r v : ℝ,
      gradient (u w) x = r • gradient (u t) x + v • gradient (u s) x := by
    obtain ⟨r,v,d,he⟩ := hh w hw
    have h₀ : u w =ᶠ[𝓝 x] (fun y => r * u t y + v * u s y + d) :=
      (h.dom.eventually_mem hx).mono he
    exact ⟨r,v,(grad_congr h₀).trans
      (grad_affine (h.analytic _ ht _ hx).differentiableAt
        (h.analytic _ hs _ hx).differentiableAt r v d)⟩
  obtain ⟨i,hi,j,hj,hij⟩ := spanning_pair (h.spans x hx)
  obtain ⟨_,_,hi'⟩ := he i hi
  obtain ⟨_,_,hj'⟩ := he j hj
  have hr := ((regular_transform hi' hj').mp hij).2
  obtain ⟨h₁,h₂,_⟩ := h.change ht hs hx hr
  exact ⟨hr,h₁,h₂⟩

end Snapshot
end Heat.Flows
