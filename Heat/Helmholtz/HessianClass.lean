module

public import Heat.Helmholtz.HessianTypes

@[expose] public section

/-! Global alternatives for a class-five triple and the corresponding bounds on its Cauchy data. -/

noncomputable section
namespace Heat.Helmholtz.Branch
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Bivariate (step step_analytic step_second normal_steps normal_coord discriminant)
open Fiber (PlaneProfile PlaneAtlas)
open Heat.Helmholtz.Invertible (GraphAt Patch)

variable {p : Point} {a b c : Scalar} {F A : Labels → ℝ} {v w z : Labels}
  {B : Set Point} {μ ν σ : ℝ} {N : Labels → Point} {i : Fin 3}


inductive Kind
  | invertible
  | moving
  | fixed

def Kind.Applies (B : Set Point) (a b c : Scalar) : Kind → Prop
  | .invertible => HasInverse B a b c
  | .moving => Rotates B a b c
  | .fixed => SingularFixed B a b

def Kind.Controls (ho : IsOpen B) (ht : Triple B a b c μ ν σ) : Kind → Prop
  | .invertible => Generic B (Patch ho ht)
  | .moving => Generic B (fun x => ∀ d e f, Triple B d e f μ ν σ →
      Line.Agree 12 a b c d e f x → EqOn d a B ∧ EqOn e b B ∧ EqOn f c B)
  | .fixed => ScalarJet.Determined B a b c μ ν σ ∨ ScalarJet.Determined B b a c ν μ σ

theorem partition (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : RankCase B a b c 3) : ∃! k, Kind.Applies B a b c k := by
  by_cases hi : HasInverse B a b c
  · refine ⟨.invertible,hi,?_⟩
    rintro (_|_|_) h
    · rfl
    · exact (excludes_rotation ht ho hc hr hi h).elim
    exact (excludes_fixed ht ho hc hr hi h).elim
  by_cases hm : Rotates B a b c
  · refine ⟨.moving,hm,?_⟩
    rintro (_|_|_) h
    · exact (hi h).elim
    · rfl
    obtain ⟨x,hx,he⟩ := hm
    exact (no_rotation ht ho hc hr h.1 hx he).elim
  refine ⟨.fixed,fixed_of_remaining ht ho hc hr hi hm,?_⟩
  rintro (_|_|_) h
  · exact (hi h).elim
  · exact (hm h).elim
  rfl

theorem controls (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : RankCase B a b c 3) (k : Kind) (h : Kind.Applies B a b c k) :
    Kind.Controls ho ht k := by
  cases k with
  | invertible =>
    obtain ⟨x,hx,F,hg⟩ := h
    exact Invertible.generic_patch ho hc ht hx hr hg
  | moving =>
    obtain ⟨x,hx,hm⟩ := h
    exact Conic.moving_global ho hc ht hr hx hm
  | fixed => exact ScalarJet.fixed_global ht ho hc hr h.1 h.2

theorem classify (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : RankCase B a b c 3) :
    (∃! k, Kind.Applies B a b c k) ∧ ∀ k, Kind.Applies B a b c k → Kind.Controls ho ht k :=
  ⟨partition ho hc ht hr,controls ho hc ht hr⟩

end Heat.Helmholtz.Branch
