module

public import Heat.Helmholtz.EnvelopeOrdinary

@[expose] public section

/-! Global rank-three classification of the spatial envelope. The
coefficient in the parallel case is independent of the patch. The
moving case is controlled by a slope calculated directly from the
Gram jets, and one common support function suffices on any connected
open part of its regular locus. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


def GlobalCase (B : Set Point) (a b f g : Scalar) : Prop :=
  ((∃ x ∈ B, obstruction f g x ≠ 0) ∧
    ∃ w, Space B a b w ∧ ∀ c, Space B a b c ↔ FourSpace B f g w c) ∨
  ((∀ x ∈ B, obstruction f g x = 0) ∧
    (IsAffine B a b f g ∨
      (¬ IsAffine B a b f g ∧ ∃ c, Uniform B f g c ∧ GlobalParallel B a b f g c) ∨
      (¬ IsAffine B a b f g ∧ (¬ ∃ c, Uniform B f g c) ∧ Generic B (Ordinary f g) ∧
        ∀ U : Set Point, IsOpen U → IsPreconnected U → U ⊆ B →
          (∀ y ∈ U, Ordinary f g y) → Developed B U a b f g)))

theorem global_case (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hr : pairRank B (u t) (u s) = 3)
    (h₀ : Classification B a b (u t) (u s)) : GlobalCase B a b (u t) (u s) := by
  rcases h₀ with h₁|⟨hz,h₁⟩
  · exact Or.inl h₁
  refine Or.inr ⟨hz,?_⟩
  rcases h₁ with hh|⟨hn,c,hu,hG⟩|⟨hn,hm,hG⟩
  · exact Or.inl hh
  · obtain ⟨x,hx,_⟩ := (rank_three_data hr).2
    obtain ⟨y,hy,hp⟩ := hG.witness ⟨x,hx⟩
    exact .inr (.inl ⟨hn,c,hu,global_parallel h ht hs hy hp⟩)
  refine .inr (.inr ⟨hn,hm,
    generic_ordinary (h.analytic _ ht) (h.analytic _ hs) h.dom h.conn hz hm hG,?_⟩)
  intro U ho hc hu hU
  apply develop ho hc
  intro y hy
  obtain ⟨N,A,e⟩ := access h ht hs hr hz (hu hy) (hU y hy).1
  exact e.ordinary h ht hs (hu hy) hn (hU y hy)

theorem global_classification (h : System B I a b u) (hr : IsGreatest (arcRank a b B '' B) 3) :
    ∃ t ∈ I, ∃ s ∈ I, Active B (u t) (u s) ∧ pairRank B (u t) (u s) = 3 ∧
      Classification B a b (u t) (u s) ∧ GlobalCase B a b (u t) (u s) := by
  obtain ⟨t,ht,s,hs,he,hr,h₀⟩ := classify h hr
  exact ⟨t,ht,s,hs,he,hr,h₀,global_case h ht hs hr h₀⟩

end Envelope

end Heat.Helmholtz.Fiber
