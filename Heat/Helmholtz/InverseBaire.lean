module

public import Heat.Helmholtz.InverseFamily
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

/-! Simultaneous local persistence of analytic branches. A countable basis in parameter space suffices, including for noncompact fibres. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)


open TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {T : X → Y → Prop} {x : X} {z : Y} {g : X → Y}

def occurring (T : X → Y → Prop) (J : Set Y) := {x | ∃ z ∈ J, T x z}

def Nearby (T : X → Y → Prop) (x : X) :=
  ∀ z, T x z → ∀ J ∈ 𝓝 z, closure (occurring T J) ∈ 𝓝 x

lemma inside (S : Set X) : ∀ᶠ x in residual X, x ∈ S → closure S ∈ 𝓝 x := by
  have h : Dense (frontier (closure S))ᶜ := by
    intro x
    rw [closure_compl,interior_frontier isClosed_closure]
    simp
  filter_upwards [residual_of_dense_open isClosed_frontier.isOpen_compl h] with x hx hs
  apply mem_interior_iff_mem_nhds.mp
  by_contra hn
  exact hx ⟨subset_closure (subset_closure hs),hn⟩

lemma nearby [SecondCountableTopology Y] (T : X → Y → Prop) :
    ∀ᶠ x in residual X, Nearby T x := by
  have hh : ∀ᶠ x in residual X, ∀ K : countableBasis Y,
      x ∈ occurring T K.val → closure (occurring T K.val) ∈ 𝓝 x :=
    eventually_countable_forall.mpr fun K => inside _
  filter_upwards [hh] with x hx z hz J hj
  obtain ⟨K,hK,he,hs⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hj
  apply mem_of_superset (hx ⟨K,hK⟩ ⟨z,he,hz⟩)
  apply closure_mono
  rintro y ⟨w,hw,h⟩
  exact ⟨w,hs hw,h⟩

lemma Nearby.follow (h : Nearby T x) (hz : T x z)
    (hg : ∀ᶠ t in 𝓝 (x,z), T t.1 t.2 → t.2 = g t.1)
    (hc : ∀ᶠ y in 𝓝 x, ¬ T y (g y) → ∀ᶠ w in 𝓝 y, ¬ T w (g w)) :
    ∀ᶠ y in 𝓝 x, T y (g y) := by
  obtain ⟨V,hv,hx,J,hj,he⟩ := ScalarJet.rectangle hg
  filter_upwards [h z hz J hj,hv.mem_nhds hx,hc] with y hy hm hn
  by_contra hh
  obtain ⟨w,⟨hw,hW⟩,s,hs,hT⟩ :=
    mem_closure_iff_nhds.mp hy _ (inter_mem (hv.mem_nhds hm) (hn hh))
  exact hW ((he w hw s hs hT) ▸ hT)

end Heat.Helmholtz.Invertible
