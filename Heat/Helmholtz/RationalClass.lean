module

public import Heat.Helmholtz.RationalCases

@[expose] public section

/-! Generic Class 4 alternatives. Every finite branch has one of the four rational systems and global determination on connected domains. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

variable {k : ChartType}

open Line (evaluate)
open Recovery (Cover)
variable {o : Point} {Y : Model o} {M : Law}

variable {μ ν σ : ℝ} {a b c : Scalar} {B : Set Point}

def Classified (ho : IsOpen B) (hp : o ∈ B) (ht : Triple B a b c μ ν σ)
    (H : Cover k a b c μ ν σ o) :=
  (Singular.singular H.model ∧ Singular.Profiles (Line.input ho hp ht) μ ν σ) ∨
  (0 < evaluate o (Singular.det H.model) ∧ ∃ u, Elliptic.Repeated u ∧
    Elliptic.Profiles u (Line.input ho hp ht) μ ν σ) ∨
  (∃ i, Test H.model i) ∧ Elliptic.Determined B H

theorem classify (ho : IsOpen B) (hc : IsPreconnected B) (hp : o ∈ B)
    (ht : Triple B a b c μ ν σ) (H : Cover k a b c μ ν σ o) (hr : Elliptic.Ordinary H.model) :
    Classified ho hp ht H := by
  by_cases hd : evaluate o (Singular.det H.model) = 0
  · have hx : Singular.singular H.model :=
      sub_eq_zero.mp (hr.1.1.rank.resolve_right (not_not.mpr hd))
    by_cases he : Singular.exceptional H.model
    · exact .inl ⟨hx,Singular.profiles_iff.mp
        (Singular.family ho hp ht H hx (hr.1.1.secondary he))⟩
    refine .inr (.inr ⟨primary_test H.system hr.1.1 hx he,?_⟩)
    intro d e f ht' K hk hd'
    exact Singular.finite ho hc hp ht ht' H K hx
      (hr.1.1.primary_pair hk.1.1 (congrArg Prod.fst hd')) he hd'
  right
  by_cases he : Roots.Resonance H.model
  · by_cases hn : Elliptic.ExactField H.model
    · refine .inl ⟨?_,Elliptic.profiles ho hp ht H hn⟩
      rw [Singular.det,map_sub,map_pow,sub_pos]
      exact he.positive H.system
    refine .inr ⟨resonance_test H.system hr.2 he hn,?_⟩
    intro d e f ht' K hk hd'
    exact Recovery.global_of_raises ht ht' ho hc hp H K
      (Elliptic.raises hr.2 hk.2 H.system K.system (congrArg Prod.fst hd') he hn) hd'
  exact .inr ⟨nonsingular_test H.system hr.1 hd he, fun d e f h K hk he' =>
    Roots.finite ho hc hp ht H hr.1 hd he d e f h K hk.1 he'⟩

theorem dense (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : pairRank B a b = 2) :
    Generic B (fun o => ∃ hp : o ∈ B, ∃ k, ∃ H : Cover k a b c μ ν σ o,
      Elliptic.Ordinary H.model ∧ Classified ho hp ht H) := by
  apply (Elliptic.atlas ho hc ht hr).imp
  rintro o hp ⟨k,H,h⟩
  exact ⟨hp,k,H,h,classify ho hc hp ht H h⟩

end Heat.Helmholtz.Rational
