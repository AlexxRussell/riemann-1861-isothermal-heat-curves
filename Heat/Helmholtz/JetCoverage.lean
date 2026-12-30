module

public import Heat.Helmholtz.JetBridge

@[expose] public section

/-! A dense open part of every scalar solution consists of ordinary or analytically marked cells. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


def Labeled (s : Spec) (r : Scalar) (G : ℝ → ℝ) (p : Point) :=
  ∃ (h : Solution s r G p) (c : Cell), c.Valid h.field

theorem some_region (ho : IsOpen U) (hn : U.Nonempty) (ha : ∀ x ∈ U, Solution s r G x) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ x ∈ V, Labeled s r G x := by
  rcases (family ha).trichotomy disk_compact ho hn with
    ⟨V,hv,hm,hs,he⟩ | ⟨V,hv,hm,hs,g,hg⟩ | ⟨V,hv,hm,hs,g,hg⟩
  · exact ⟨V,hv,hm,hs,fun x hx => ⟨_,_,clear_cell (ha _ (hs hx)) (he x hx)⟩⟩
  · refine ⟨V,hv,hm,hs,fun x hx => ⟨_,_,simple_cell (ha _ (hs hx)) (hg x hx).1 ?_⟩⟩
    exact (hv.eventually_mem hx).mono fun y hy => (hg y hy).2
  refine ⟨V,hv,hm,hs,fun x hx => ⟨_,_,double_cell (ha _ (hs hx)) (hg x hx).1 ?_⟩⟩
  exact (hv.eventually_mem hx).mono fun y hy => (hg y hy).2

lemma generic_of_regions {P : Point → Prop} (ho : IsOpen B)
    (h : ∀ U : Set Point, IsOpen U → U.Nonempty → U ⊆ B →
      ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ x ∈ V, P x) :
    Generic B P := by
  let S := {x | x ∈ B ∧ P x}
  refine ⟨interior S,isOpen_interior,fun _ hx => (interior_subset hx).1,?_,
    fun _ hx => (interior_subset hx).2⟩
  intro x hx
  apply mem_closure_iff.mpr
  intro W hw hy
  obtain ⟨V,hv,⟨y,hm⟩,hs,he⟩ := h (W ∩ B) (hw.inter ho) ⟨x,hy,hx⟩ inter_subset_right
  have hh : V ⊆ S := fun y hy => ⟨(hs hy).2,he y hy⟩
  exact ⟨y,(hs hm).1,interior_maximal hh hv hm⟩

theorem coverage (ho : IsOpen U) (h : ∀ x ∈ U, s.ScalarSystem r G x) :
    Generic U (Labeled s r G) := by
  apply generic_of_regions ho
  intro V hv hn hs
  exact some_region hv hn fun y hy => (ho.eventually_mem (hs hy)).mono h

lemma restrict_generic {P : Point → Prop} (hs : U ⊆ B) (hd : B ⊆ closure U)
    (h : Generic U P) : Generic B P := by
  obtain ⟨V,hv,ht,he,hp⟩ := h
  exact ⟨V,hv,ht.trans hs,hd.trans (closure_minimal he isClosed_closure),hp⟩

variable {a b c : Scalar}

theorem chart_coverage (h : Generic U (s.Represents a b c r G)) :
    Generic U (fun x => ∃ (e : Chart s a b c r G x) (I : Cell), I.Valid e.solution.field) := by
  obtain ⟨V,hv,hs,hd,he⟩ := h
  apply restrict_generic hs hd
  apply (coverage hv (fun y hy => (he y hy).1)).imp
  rintro x hx ⟨_,I,hI⟩
  exact ⟨(hv.eventually_mem hx).mono he,I,hI⟩

end Heat.Helmholtz.ScalarJet
