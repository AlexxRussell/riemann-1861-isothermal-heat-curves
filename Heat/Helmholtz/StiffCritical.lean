module

public import Heat.Helmholtz.StiffCombine

@[expose] public section

/-! At a stationary mark the derivative of the evaluated quartic does not involve the mark velocity. -/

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


lemma Reaction.critical [Fintype ι] (h : Reaction s u x v (n+1) U Y L)
    (hv : Probe (readAt p) s u x v) (hl : evaluate (p x) L ≠ 0)
    (hm : ∀ i, Firm s u x v (n+1) (M i))
    (he : ∀ j, (∑ i, Ray.raiseReal (d j (U i)) * M i) = 0) :
    ScalarJet.combine (fun i => M i x) Y ∈ cvanish (p x) (n+2) := by
  apply c_raise
  · exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (ScalarJet.lift_small (h.flat i))
  intro j
  have hu := (h.component j).force hv hl hm (he j)
  rw [ScalarJet.combine,map_sum]
  simp only [cd_mul,cd_lift,Finset.sum_add_distrib]
  exact add_mem hu (sum_mem fun i _ => Ideal.mul_mem_right _ _ (ScalarJet.lift_small (h.flat i)))

lemma ell_static (o : Point) (t : Point) (i : Fin 3) : pd t (ell o i) = 0 := by
  have he : cd t (QuadraticAlgebra.omega : GA o) = 0 := by
    have h : QuadraticAlgebra.omega = ScalarJet.solid o Complex.I := by
      apply QuadraticAlgebra.ext <;> simp [ScalarJet.solid]
    rw [h,Invertible.cd_solid]
  fin_cases i <;> simp [ell,pow_two,Derivation.leibniz,pd_X,pd_C,he]
  rw [←one_add_one_eq_two,map_add]
  simp

lemma constant_contraction [Fintype ι] (q : ι → Polynomial (GA o)) (a : ι → germs o)
    (t : Point) (h : ∀ i, pd t (q i) = 0) :
    pd t (ScalarJet.contract q a) = ScalarJet.contract q (fun i => diff t (a i)) := by
  simp only [ScalarJet.contract,map_sum,Derivation.leibniz,h,pd_C,cd_lift,mul_zero,
    zero_add,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Stiff

end Heat.Helmholtz.Rational
