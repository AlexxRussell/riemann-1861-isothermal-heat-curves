module

public import Heat.Helmholtz.FibreGeneric
public import Heat.Helmholtz.HessianClass

@[expose] public section

/-! Actual invertible Helmholtz triples on the whole connected domain meet a finite atlas with zero or two free functions. -/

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

def curves (A B C : Scalar) (μ ν σ : ℝ) : Profiles := ⟨![A,B,C],![μ,ν,σ]⟩

lemma fits_original (ho : IsOpen S₀) (hp : o ∈ S₀) (ht : Triple S₀ A B C μ ν σ)
    (hr : Ray.Ordinary A B C o) :
    Fits (curves A B C μ ν σ) (Ray.ofTriple ho hp ht hr) := by
  refine ⟨rfl,fun i => ?_⟩
  fin_cases i
  · exact ⟨Reg.eigen_analytic ho ht.first _ hp,rfl⟩
  · exact ⟨Reg.eigen_analytic ho ht.second _ hp,rfl⟩
  exact ⟨Reg.eigen_analytic ho ht.third _ hp,rfl⟩

def Tables (F : Equations) (Z : Menu) := ∀ t R, Atlas t R (F t R) (Z t R)

theorem tables : ∃ F Z, Tables F Z := by
  choose F Z h using atlas
  exact ⟨F,Z,h⟩

def Classified (Z : Menu) (q : Ray.Seed) :=
  (∃ t, ∃ r : Ray.RegularSeed t, r.seed = q) ∨
  (∃ t R, ∃ r : PairSeed t R, r.seed = q ∧ Available (Z t R) r)

def Covered (Z : Menu) (ho : IsOpen S₀) (ht : Triple S₀ A B C μ ν σ) (o : Point) :=
  ∃ hp : o ∈ S₀, ∃ hr : Ray.Ordinary A B C o, Classified Z (Ray.ofTriple ho hp ht hr)

theorem Tables.cover (h : Tables F Z) (ho : IsOpen S₀) (hc : IsPreconnected S₀)
    (ht : Triple S₀ A B C μ ν σ) (hr : RankCase S₀ A B C 3)
    (hi : Heat.Helmholtz.Branch.HasInverse S₀ A B C) : Generic S₀ (Covered Z ho ht) := by
  obtain ⟨p,hp,G,hg⟩ := hi
  have h₁ := Invertible.generic_patch ho hc ht hp hr hg
  have h₂ := Ray.generic_ordinary ho hc ht hr
  have h₃ := common (curves A B C μ ν σ) Z ho
  apply (h₁.and (h₂.and h₃)).imp
  rintro x hx ⟨hG,hx',hs⟩
  let s := Ray.ofTriple ho hx ht hx'
  refine ⟨hx,hx',?_⟩
  obtain ⟨L,hL⟩ := hG.ordinary hx
  by_cases hk : Wave.Single L
  · obtain ⟨t,R,r,he⟩ := Ray.pair_cover s L hL hk
    have hf : Fits (curves A B C μ ν σ) r.seed := by
      rw [he]
      exact fits_original ho hx ht hx'
    have ht' := hs t R r (by rw [he];rfl) hf
    exact Or.inr ⟨t,R,r,he,(h t R).2.2.2 r ht'⟩
  exact Or.inl (Ray.regular_cover s L hL hk)

end Fibre

end Heat.Helmholtz.Rational
