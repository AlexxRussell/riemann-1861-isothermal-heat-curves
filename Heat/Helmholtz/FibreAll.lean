module

public import Heat.Helmholtz.FibreCoverage
public import Heat.Helmholtz.RayCoverage
public import Heat.Helmholtz.StiffRedundant

@[expose] public section

/-! A finite line atlas with zero or two free inputs for all pairwise independent triples of rank three. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

open Null (atPoint diff)
variable {A B C : Scalar} {U V W : germs o}

open ScalarJet (GA Uses derivativeFamily)
open Heat.Helmholtz.Invertible (Tracks run bend Bin simple)
open Conic (RingC)
variable {H : Fin 3 → germs o} {S : Invertible.Sheet H} {ζ : GA o}
  {g : Point → ℂ} {i : Fin 3}

open Ray (Seed PairSeed Pattern Readout Extended Coordinate)
variable {t : Pattern} {R : Readout} {e : Test (Extended t)} {r : PairSeed t R}

variable {μ ν σ : ℝ} {S₀ : Set Point} {F : Equations} {Z : Menu}

open Heat.Helmholtz.Branch (Kind)

structure Systems (F : Equations) (Z : Menu) : Prop where
  pair : Tables F Z
  discrete : ∀ t, Ray.Checked (Ray.chart t) (Ray.testExtended t) (Ray.localExtended t)
  moving : Ray.Checked Ray.atlas (Ray.gate 12) (Ray.Local 12)
  fixed : ∀ b, Ray.Checked (Stiff.atlas b) Stiff.guard Stiff.Rebuilt

def Generated (Z : Menu) (ho : IsOpen S₀) (ht : Triple S₀ A B C μ ν σ) : Kind → Prop
  | .invertible => Generic S₀ (Covered Z ho ht)
  | .moving => Generic S₀ (Ray.Covered ho ht)
  | .fixed => Stiff.Covered S₀ A B C μ ν σ ∨ Stiff.Covered S₀ B A C ν μ σ

theorem systems : ∃ F Z, Systems F Z := by
  obtain ⟨F,Z,h⟩ := tables
  exact ⟨F,Z,h,Ray.regular_chart,Ray.full_rank,Stiff.full⟩

theorem Systems.classify (h : Systems F Z) (ho : IsOpen S₀) (hc : IsPreconnected S₀)
    (ht : Triple S₀ A B C μ ν σ) (hr : RankCase S₀ A B C 3) :
    (∃! k, Kind.Applies S₀ A B C k) ∧ ∀ k, Kind.Applies S₀ A B C k → Generated Z ho ht k := by
  refine ⟨Heat.Helmholtz.Branch.partition ho hc ht hr,?_⟩
  rintro (_|_|_) hi
  · exact h.pair.cover ho hc ht hr hi
  · obtain ⟨x,hx,hm⟩ := hi
    exact Ray.moving ho hc ht hr hx hm
  exact Stiff.coverage ho hc ht hr hi

end Fibre

end Heat.Helmholtz.Rational
