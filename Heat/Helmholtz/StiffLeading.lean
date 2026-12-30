module

public import Heat.Helmholtz.StiffBlock

@[expose] public section

/-! The quadratic and cubic annihilators of the leading harmonic quintic response. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Line (terms)
variable {C : Fin 3 → germs o} {H V : germs o} {η : ℝ}

open Line (expand diff_sum lap_diff)
open Recovery (High)
open ScalarJet (advance quad cubic)
variable {ι : Type*} {U Y : ι → germs o}


lemma principal (hu : Filtered (V - terms C (Line.grad F)) 2)
    (hf : F ∈ vanish o 4) (hv : V ∈ vanish o 3) (hl : Line.lap V = 0)
    (hd : Line.lap F = Null.const o η * V) :
    terms (ScalarJet.quad η C) (expand (Line.grad F)) ∈ vanish o 3 ∧
    terms (ScalarJet.cubic η C) (expand (expand (Line.grad F))) ∈ vanish o 2 := by
  have hs : Packet η C 3 (fun _ : Unit => F) (fun _ => V) := by
    refine ⟨fun _ => hd,fun _ => ?_,fun _ => hu.high⟩
    constructor
    · rw [Recovery.jet_point]
      exact hf
    rw [Recovery.jet_point,hd]
    exact Ideal.mul_mem_left _ _ hv
  have ht : Packet η C 2 (Line.grad F) (Line.grad V) :=
    ⟨fun i => hs.next.drift ((),i),fun i => hs.next.low ((),i),fun i => hs.next.lead ((),i)⟩
  have hh := hu.reduced
  rw [Recovery.lap_sub,hl] at hh
  have hp := hh.add (ht.trace C)
  rw [sub_add_sub_cancel,zero_sub] at hp
  have hp' : High (vanish o 0) 2 (terms (ScalarJet.quad η C) (expand (Line.grad F))) := by
    simpa only [neg_one_mul,neg_neg,ScalarJet.quad] using hp.mul (-1)
  have h₁ := hp'.ordinary
  have h₂ := hp'.trace
  have h₃ := (ht.next.trace (ScalarJet.quad η C)).ordinary
  rw [Recovery.jet_point] at h₁ h₂ h₃
  refine ⟨h₁,?_⟩
  have hh' := sub_mem h₂ h₃
  rwa [sub_sub_cancel] at hh'

end Stiff

end Heat.Helmholtz.Rational
