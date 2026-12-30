module

public import Heat.Helmholtz.StiffComplex

@[expose] public section

/-! A complex equation with stationary coefficients transfers to the first varying tensor. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}

open Ray (Tensor Path Top packet)
open Conic (RingC)
open ScalarJet (P R)
variable {T : Tensor 5}

open Line (expand)
variable {ι : Type*} {U : ι → Batch p} {Y : ι → germs (p x)} {L : germs (p x)}

open ScalarJet (GA lift cvanish ell grow combine act contract)
open Ray (Firm Disc Stable Family valueC formal partialC)
variable {z : ComplexBatch p} {Q : ι → Ray.Family p}

open Heat.Helmholtz.Invertible (cd cd_lift cd_mul pd pd_C pd_X)
variable {M : ι → ComplexBatch p}


lemma Reaction.force [Fintype ι] (h : Reaction s u x v n U Y L)
    (hv : Probe (readAt p) s u x v) (hl : evaluate (p x) L ≠ 0)
    (hm : ∀ i, Firm s u x v (n+1) (M i))
    (he : (∑ i, Ray.raiseReal (U i) * M i) = 0) :
    ScalarJet.combine (fun i => M i x) Y ∈ cvanish (p x) (n+1) := by
  have ht := (Variation.sum (fun i => Variation.scalar (h.response i) (hm i))).silent hv he
  apply ScalarJet.c_divide (z:=lift (p x) L) (by simpa [Line.ev] using hl)
  rw [ScalarJet.combine,Finset.mul_sum]
  simpa only [map_mul,mul_assoc] using ht

lemma Reaction.component (h : Reaction s u x v (n+1) U Y L) (i : Fin 3) :
    Reaction s u x v n (fun a => d i (U a)) (fun a => Line.grad (Y a) i) L := by
  refine ⟨fun a => Line.lower (h.flat a) (axis i),fun a => ?_⟩
  apply ((h.response a).grad i).change
  rw [Line.grad,diff_mul,Line.grad,add_sub_cancel_right]
  exact Ideal.mul_mem_left _ _ (h.flat a)

lemma c_raise {z : GA o} (h : z ∈ cvanish o n)
    (hg : ∀ i, cd (axis i) z ∈ cvanish o n) : z ∈ cvanish o (n+1) := by
  rw [ScalarJet.c_parts,←Recovery.jet_point]
  refine ⟨Recovery.raise ?_ (fun i => ?_),Recovery.raise ?_ (fun i => ?_)⟩
  · rw [Recovery.jet_point];exact h.1
  · rw [Recovery.jet_point];exact (hg i).1
  · rw [Recovery.jet_point];exact h.2
  rw [Recovery.jet_point];exact (hg i).2

end Stiff

end Heat.Helmholtz.Rational
