module

public import Heat.Flows.EqualBasic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


structure Axis (B : Set Point) (a b : Scalar) (d w : Point) : Prop where
  nonzero : ∀ x ∈ B, motion d w x ≠ 0
  kills : ∀ f, spatial B (fibres a b) f → Kills B d w f

theorem local_motion (h : Data B a b) (hf : stable B (fibres a b) f)
    (hg : stable B (fibres a b) g) (hx : x ∈ B) (hr : regular f g x) : BasicPair f g x := by
  have af := hf.spatial.1
  have ag := hg.spatial.1
  have he : ∀ᶠ y in 𝓝 x, regular f g y :=
    (anaTangent (af x hx) (ag x hx)).continuousAt.eventually_ne hr
  refine ⟨af _ hx,ag _ hx,hr,?_⟩
  filter_upwards [h.dom.mem_nhds hx,he] with y hy hr'
  refine ⟨?_,vertical h hf.spatial hg.spatial hf.lap.spatial hy hr',
    vertical h hf.spatial hg.spatial hg.lap.spatial hy hr'⟩
  funext i
  change D (Heat.Helmholtz.tangent f g y) (gram f g) y i = 0
  rw [← D_coord _ (anaGram (af _ hy) (ag _ hy)) i]
  fin_cases i
  · exact vertical h hf.spatial hg.spatial (closed h hf.spatial hf.spatial) hy hr'
  · exact vertical h hf.spatial hg.spatial (closed h hf.spatial hg.spatial) hy hr'
  exact vertical h hf.spatial hg.spatial (closed h hg.spatial hg.spatial) hy hr'

lemma free (h : Data B a b) (hn : d ≠ 0 ∨ w ≠ 0)
    (hk : ∀ f, spatial B (fibres a b) f → Kills B d w f) (hx : x ∈ B) : motion d w x ≠ 0 := by
  intro he
  have hw : w ≠ 0 := by
    intro hh
    have hd : d = 0 := by simpa [motion,hh] using he
    exact hn.elim (fun h => h hd) (fun h => h hh)
  have aux {u} (hu : spatial B (fibres a b) u) :
      ∃ k : ℝ, gradient u x = k • w := by
    have hh := (hk u hu).transport h.dom hx (hu.1 x hx)
    rw [he,show D 0 (gradient u) x = 0 from map_zero _] at hh
    exact parallel hh.symm hw
  obtain ⟨f,g,hf,hg,hr⟩ := h.labels x hx
  obtain ⟨_,hs⟩ := aux hf.spatial
  obtain ⟨_,ht⟩ := aux hg.spatial
  exact hr (by rw [hs,ht,map_smul,map_smul,LinearMap.smul_apply,cross_self,smul_zero,smul_zero])

theorem axis_exists (h : Data B a b) (hn : B.Nonempty) : ∃ d w, Axis B a b d w := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨f,g,hf,hg,hr⟩ := h.labels x hx
  obtain ⟨d,w,hne,hk⟩ := (local_motion h hf hg hx hr).global_motion h.conn hx
  have hh (v) (hv : spatial B (fibres a b) v) : Kills B d w v := by
    apply hk v hv.1
    have he : ∀ᶠ y in 𝓝 x, regular f g y :=
      (anaTangent (hf.spatial.1 x hx) (hg.spatial.1 x hx)).continuousAt.eventually_ne hr
    filter_upwards [h.dom.mem_nhds hx,he] with y hy hr'
    exact vertical h hf.spatial hg.spatial hv hy hr'
  exact ⟨d,w,fun _ => free h hne hh,hh⟩

end EqualMetric
end Heat.Flows
