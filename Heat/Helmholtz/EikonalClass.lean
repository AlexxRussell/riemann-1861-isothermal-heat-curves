module

public import Heat.Helmholtz.EikonalConverse
public import Heat.Helmholtz.EllipticFinite

@[expose] public section

/-! An ordinary rank-two Gram pair yields an angular family, a holomorphic family, or a triple determined globally by its finite record. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Recovery (Cover ChartType)
open Umbilic (walk)
open Singular (alongGram secondGram seed)
variable {p : Point} {μ ν σ : ℝ} {a b c : Scalar} {B : Set Point} {k : ChartType}
  {u : Q p} {d : ℂ → ℂ}

theorem profiles (ho : IsOpen B) (hp : p ∈ B) (ht : Triple B a b c μ ν σ)
    (H : Cover k a b c μ ν σ p) (he : ExactField H.model) :
    ∃ u, Repeated u ∧ Profiles u (Line.input ho hp ht) μ ν σ := by
  obtain ⟨z,f,h⟩ := gauge H.system he
  obtain ⟨u,hu,hp₀,hr⟩ := h.potential H.system
  have hg := h.regular H.system hu hp₀
  obtain ⟨d,hd⟩ := hp₀.drift
  refine ⟨u,hr,hg,d,hd,fun i => (hg.mode hd).mp ⟨?_,Line.input_wave ho hp ht i⟩⟩
  rw [transverse,h.direction H.system hu,Singular.walk_scalar,Singular.input_basic ho hp ht H i,
    mul_zero]

def Classified (ho : IsOpen B) (hp : p ∈ B) (ht : Triple B a b c μ ν σ)
    (H : Cover k a b c μ ν σ p) :=
  (Singular.singular H.model ∧ Singular.Profiles (Line.input ho hp ht) μ ν σ) ∨
  (0 < evaluate p (Singular.det H.model) ∧ ∃ u, Repeated u ∧
    Profiles u (Line.input ho hp ht) μ ν σ) ∨
  Determined B H

theorem classify (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (ht : Triple B a b c μ ν σ) (H : Cover k a b c μ ν σ p) (hr : Ordinary H.model) :
    Classified ho hp ht H := by
  rcases alternatives ho hc hp ht H hr with hs|⟨hd,he⟩|hu
  · exact Or.inl hs
  · exact Or.inr (Or.inl ⟨hd,profiles ho hp ht H he⟩)
  exact Or.inr (Or.inr hu)

theorem dense (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : pairRank B a b = 2) :
    Generic B (fun p => ∃ hp : p ∈ B, ∃ k, ∃ H : Cover k a b c μ ν σ p,
      Ordinary H.model ∧ Classified ho hp ht H) := by
  apply (atlas ho hc ht hr).imp
  rintro p hp ⟨k,H,h⟩
  exact ⟨hp,k,H,h,classify ho hc hp ht H h⟩

end Heat.Helmholtz.Elliptic
