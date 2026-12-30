module

public import Heat.Helmholtz.RealizeRecord

@[expose] public section

/-! A finite polynomial criterion for existence of a genuine analytic chart solving the rational equations. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

variable {X : ℕ → ℕ → Batch p} {Y : Recovery.Rows o}

variable {σ : ℝ} {P : Recovery.Patch M A B C σ o}

lemma Genuine.regular (hg : Genuine k y o t) (hm : Mark t y) : Regular y := by
  obtain ⟨A,B,C,P,rfl⟩ := hg
  have h : values (record P) = y := funext hm
  rw [←h]
  exact actual_regular _

theorem charts (k : ChartType) (l : Fin 4) :
    ∃ L : System87, ∃ P : Finset (Poly Ext),
      (∀ R : Record k, Test R.cover.model l →
        Regular (values R) ∧ ∀ q ∈ P, applyAt (extend L (values R)) q = 0) ∧
      ∀ o y, (Regular y ∧ ∀ q ∈ P, applyAt (extend L y) q = 0) ↔
        ∃! t : Index → germs o, Solution L o y t ∧ Preserves L (atlas k l) t ∧ Genuine k y o t := by
  obtain ⟨L,h⟩ := atlas_graph k l
  obtain ⟨P,hP⟩ := h.finite
  refine ⟨L,P,fun R hr => ⟨actual_regular R,(hP R.point (values R)).mp (h.member R hr)⟩,
    fun o y => ?_⟩
  rw [←hP o]
  constructor
  · rintro ⟨hr,hy⟩
    obtain ⟨t,ht,hp,φ,he⟩ := h.sends hy
    have hs : Represents φ (gather (records k l)) t := he
    exact ⟨t,⟨ht,hp,hs.genuine ht.value hr⟩,fun _ hh => ht.unique hh.1⟩
  rintro ⟨t,⟨ht,hp,hg⟩,_⟩
  exact ⟨hg.regular ht.value,h.certify ht hp⟩

end Realize

end Heat.Helmholtz.Rational
