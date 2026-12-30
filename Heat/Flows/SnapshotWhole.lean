module

public import Heat.Flows.SnapshotOrbit
public import Heat.Flows.SnapshotCoeff

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

open Quadratic

def Variation (a b : Scalar) (B : Set Point) (p : Point) :=
  ∃ y ∈ fibre a b B p, gram a b y ≠ gram a b p

def Collinear (a b : Scalar) (B : Set Point) (p : Point) :=
  ∀ y ∈ fibre a b B p, ∀ z ∈ fibre a b B p,
    (gram a b y - gram a b p) ⨯₃ (gram a b z - gram a b p) = 0

lemma rank_two_test (hp : p ∈ U) :
    rankOn a b U = 2 ↔
      (∃ y ∈ U, gram a b y ≠ gram a b p) ∧
      ∀ y ∈ U, ∀ z ∈ U, (gram a b y - gram a b p) ⨯₃ (gram a b z - gram a b p) = 0 := by
  constructor
  · intro h
    constructor
    · by_contra! hn
      have he := rankOn_one (a := a) (b := b)
        (s := U) (fun x hx y hy => (hn x hx).trans (hn y hy).symm)
      omega
    intro y hy z hz
    by_contra hn
    have hh := three_le_rankOn hp hy hz hn
    omega
  rintro ⟨⟨y,hy,hne⟩,hc⟩
  exact le_antisymm (rankOn_le_two hp (sub_ne_zero.mpr hne)
    (fun z hz => parallel (hc y hy z hz) (sub_ne_zero.mpr hne))) (two_le_rankOn hp hy hne)

lemma global_two_iff (hp : p ∈ B) :
    globalRank a b B p = 2 ↔ Variation a b B p ∧ Collinear a b B p :=
  rank_two_test (self_mem_fibre hp _ _)

lemma Chart.fibre_gradient (h : Chart B a b)
    (hf : ∀ x ∈ B, ContDiffAt ℝ 2 f x) (hb : basicOnFibres a b B f) (p : Point) :
    ∃ r s : ℝ, ∀ x ∈ fibre a b B p, gradient f x = r • gradient a x + s • gradient b x := by
  obtain ⟨F,hF,he⟩ := global_profile h.dom h.left h.right h.reg hf hb
  refine ⟨fderiv ℝ F (pair a b p) e₁,fderiv ℝ F (pair a b p) e₂,?_⟩
  intro x hx
  have hh : f =ᶠ[𝓝 x] F ∘ pair a b := (h.dom.eventually_mem hx.1).mono he
  rw [grad_congr hh,grad_chain ((h.left _ hx.1).differentiableAt (by decide))
    ((h.right _ hx.1).differentiableAt (by decide))
    ((hF _ (mem_image_of_mem _ hx.1)).differentiableAt (by decide)),pair_eq_iff.mpr hx.2]

/-- Across separate components of one fibre the change of gradients
is still a single matrix, provided both snapshots respect whole fibres. -/
theorem Chart.global_change (h : Chart B a b)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ B, ContDiffAt ℝ 2 g y)
    (hF : basicOnFibres a b B f) (hG : basicOnFibres a b B g)
    (hp : p ∈ B) (hr : regular f g p) :
    rankOn f g (fibre a b B p) = globalRank a b B p ∧
      ∀ y ∈ fibre a b B p, regular f g y := by
  obtain ⟨_,_,h₁⟩ := h.fibre_gradient hf hF p
  obtain ⟨_,_,h₂⟩ := h.fibre_gradient hg hG p
  have hm := self_mem_fibre hp a b
  have hn := ((regular_transform (h₁ _ hm) (h₂ _ hm)).mp hr).1
  exact ⟨rank_transform hn h₁ h₂,
    fun y hy => (regular_transform (h₁ _ hy) (h₂ _ hy)).mpr ⟨hn,h.reg _ hy.1⟩⟩

def OneOrbit (B : Set Point) (a b : Scalar) :=
  ∃ G : Generator, G.Admissible B ∧ ∀ x ∈ B, ∀ y, y ∈ arc a b B x ↔ Piece B G x y

/-- Full-fibre rank two permits exactly two disjoint possibilities for
the connected-arc rank. In the orbit case every fibre must meet at least
two different orbit pieces with different Gram matrices. -/
theorem System.whole_two (h : System B I a b u) (hn : B.Nonempty)
    (hw : ∀ x ∈ B, globalRank a b B x = 2) :
    (∀ p ∈ B, Variation a b B p ∧ Collinear a b B p) ∧
    ((Generic B (fun x => arcRank a b B x = 2) ∧ ¬ OneOrbit B a b) ∨
      (OneOrbit B a b ∧ ∀ p ∈ B, arcRank a b B p = 1 ∧
        ∃ y ∈ fibre a b B p, y ∉ arc a b B p ∧ gram a b y ≠ gram a b p)) := by
  refine ⟨fun _ hp => (global_two_iff hp).mp (hw _ hp),?_⟩
  obtain ⟨m,⟨hl,_,⟨⟨x,hx,he⟩,hub⟩,hg,_⟩,_⟩ := h.generic hn
  have ht := (arcRank_le_globalRank a b B x).trans_eq (hw x hx)
  by_cases hm : m = 2
  · left
    rw [hm] at hg
    refine ⟨hg,fun ho => ?_⟩
    have h₁ := (h.orbit_iff hn).mpr ho x hx
    omega
  right
  have hm' : m = 1 := by omega
  have h₁ (y) (hy : y ∈ B) : arcRank a b B y = 1 :=
    le_antisymm ((hub (mem_image_of_mem _ hy)).trans_eq hm') (by simp [arcRank,rankOn])
  refine ⟨(h.orbit_iff hn).mp h₁,fun p hp => ⟨h₁ _ hp,?_⟩⟩
  obtain ⟨y,hy,hne⟩ := variation (hw _ hp)
  refine ⟨y,hy,?_,hne⟩
  intro hc
  have hh : 2 ≤ arcRank a b B p := two_le_rankOn (mem_arc a b hp) hc hne
  rw [h₁ _ hp] at hh
  omega

end Snapshot
end Heat.Flows
