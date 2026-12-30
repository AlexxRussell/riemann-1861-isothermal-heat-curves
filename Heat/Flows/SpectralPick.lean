module

public import Heat.Flows.SpectralEvaluate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
open scoped Topology
variable {p : Labels} {U : Set Labels} {t : ℝ}


inductive Slot where
  | word (w : Words)
  | fill (v : RealRow)

abbrev Pick := Fin 4 → Slot

def Slot.fee : Slot → ℕ
  | word w => 2*w.length
  | fill _ => 7

def Slot.weight : Slot → ℕ
  | word w => 3+w.length
  | fill _ => 2

def Slot.output (r : Words → Vec) : Slot → Vec
  | word w => r w
  | fill v => fun i => C (v i)

def total (K : Pick) := ∑ i, (K i).fee
def amount (K : Pick) := ∑ i, (K i).weight
def pack (K : Pick) (r : Words → Vec) := Matrix.of fun i => (K i).output r

def dummy (K : Pick) := Finset.univ.filter (fun i => (K i).fee = 7)

def rowsBelow (K : Pick) (k : ℕ) : Set (Fin 4) := {i | (K i).fee < 2*k}

def Best (R : Rows) (U : Set Labels) (K : Pick) :=
  ∀ q ∈ U, ∀ t : ℝ, ∀ L : Pick, (table t (pack L (R q))).det ≠ 0 → total K ≤ total L

variable {K : Pick} {R : Rows}

lemma pick (R : Rows) (hn : U.Nonempty) :
    ∃ K : Pick, Best R U K ∧ ∃ p ∈ U, ∃ t, (table t (pack K (R p))).det ≠ 0 := by
  classical
  let Q := fun n => ∃ K : Pick, total K = n ∧ ∃ p ∈ U, ∃ t, (table t (pack K (R p))).det ≠ 0
  have h : ∃ n, Q n := by
    obtain ⟨p,hp⟩ := hn
    let L : Pick := fun i => Slot.fill ((1 : RealTable) i)
    refine ⟨_,L,rfl,p,hp,0,?_⟩
    have he : table 0 (pack L (R p)) = 1 := by
      apply Matrix.ext
      intro i j
      exact eval_C
    rw [he,det_one]
    exact one_ne_zero
  obtain ⟨K,he,hK⟩ := Nat.find_spec h
  refine ⟨K,fun p hp t L hL => ?_,hK⟩
  rw [he]
  exact Nat.find_min' h ⟨L,rfl,p,hp,t,hL⟩

end Spectral
end Heat.Flows
