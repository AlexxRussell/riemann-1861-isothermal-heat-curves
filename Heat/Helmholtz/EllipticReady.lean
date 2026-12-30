module

public import Heat.Helmholtz.EllipticStrata

@[expose] public section

/-! Ordinary points in the full rank-two chart, including changes of signature. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

open Singular (det)
variable {p : Point} {H K : Model p} {ζ : ℂ} {r s : germs p} {M : Recovery.Law}

lemma Full.ready (h : Full X) : Ground P fun x a => Ready (X x a) := by
  intro U ho hu hU
  by_cases hn : ∃ x ∈ U, ∃ a : P x, 0 < evaluate x (det (X x a))
  · obtain ⟨x,hx,a,hp⟩ := hn
    have hh : Coherent (P:=P) (fun x a => det (X x a)) := h.det
    obtain ⟨f,hf⟩ := hh x a
    obtain ⟨h₁,h₂⟩ := hf.self_of_nhds a
    dsimp only at h₂
    rw [h₂,Line.evaluate_at] at hp
    obtain ⟨W,hW,hw,hxW⟩ := mem_nhds_iff.mp
      ((ho.eventually_mem hx).and (hf.and (h₁.continuousAt.eventually (lt_mem_nhds hp))))
    let R := fun y => y ∈ W
    have hi : ∀ y, R y → P y := fun y hy => hU y (hW hy).1
    have ht : ∀ y, ∀ b : R y, 0 < evaluate y (det (X y (hi y b))) := by
      intro y b
      obtain ⟨hy,he⟩ := (hW b).2.1 (hi y b)
      dsimp only at he
      rw [he,Line.evaluate_at]
      exact (hW b).2.2
    obtain ⟨T,ht₁,ht₂,ht₃,ht₄⟩ := (h.restrict hi).positive ht W hw ⟨x,hxW⟩ (fun _ h => h)
    exact ⟨T,ht₁,ht₂,fun _ b => (hW (ht₃ b)).1,fun y b _ => ht₄ y b (ht₃ b)⟩
  refine ⟨U,ho,hu,Subset.rfl,?_⟩
  intro x hx a ζ hz hne
  obtain ⟨hp,_⟩ := signs hz hne
  exact (hn ⟨x,hx,a,hp⟩).elim

def Ordinary (H : Model p) := Roots.Ordinary H ∧ Ready H

lemma Full.ordinary (h : Full X) : Ground P fun p a => Ordinary (X p a) :=
  (Roots.ground h.toSmooth).and h.ready

abbrev HasSeed := Singular.Meets (@Ordinary)

theorem atlas {a b c : Scalar} {μ ν σ : ℝ} {B : Set Point}
    (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : pairRank B a b = 2) : Generic B (HasSeed a b c μ ν σ) :=
  Singular.atlas_of_ground (@Ordinary) (fun a b C E => (full a b C E).ordinary)
    ho hc ht hr

end Heat.Helmholtz.Elliptic
