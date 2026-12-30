module

public import Heat.Helmholtz.JetLeading

@[expose] public section

/-! Polynomial contraction over complexified germs and its leading variation. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

open Cylinder (Spec)
variable {p : Point} {s : Spec} {A B : Field s p} {n : ℕ} {ι : Type*}


variable [Fintype ι] {U V H : ι → germs p} {L : germs p} {m N : ℕ}

def contract (q : ι → Polynomial (GA p)) (U : ι → germs p) :=
  ∑ i, C (lift p (U i)) * q i

def combine (u : ι → GA p) (U : ι → germs p) := ∑ i, lift p (U i) * u i

def act (q : ι → Polynomial (GA p)) (z : GA p) (i : ι) := (q i).eval z

lemma eval_contract (q : ι → Polynomial (GA p)) (U : ι → germs p) (z : GA p) :
    (contract q U).eval z = combine (act q z) U := by
  unfold contract
  change (evalRingHom z) (∑ i, C (lift p (U i)) * q i) = _
  simp only [map_sum,coe_evalRingHom,eval_mul,eval_C,act,combine]

lemma deriv_contract (q : ι → Polynomial (GA p)) (U : ι → germs p) :
    derivative (contract q U) = contract (fun i => derivative (q i)) U := by
  simp only [contract,derivative_sum,derivative_C_mul]

lemma contract_close (q : ι → Polynomial (GA p)) (z : GA p) (h : Close n U V) :
    (contract q U).eval z - (contract q V).eval z ∈ cvanish p n := by
  rw [eval_contract,eval_contract,combine,combine,←Finset.sum_sub_distrib]
  apply (cvanish p n).sum_mem
  intro i _
  rw [← sub_mul,←map_sub]
  exact (cvanish p n).mul_mem_right _ (lift_small (h i))

omit [Fintype ι] in
lemma Change.lower (h : Change A B n U V H L) (he : Matched (compare A B) N (N+2))
    (hm : n+1+m ≤ N) : Close m V U := by
  intro i
  exact he.bound (compare_model A B) (by omega) (h.diff i) hm (by omega)

lemma Change.equation (h : Change A B n U V H L) (he : Matched (compare A B) N (N+2))
    (hm : n+m ≤ N) (hl : evaluate p L ≠ 0) (q : ι → Polynomial (GA p)) (z : GA p)
    (hc : (contract q V).eval z - (contract q U).eval z ∈ cvanish p m) :
    combine (act q z) H ∈ cvanish p m := by
  apply c_divide (z := lift p L) (by simpa [ev] using hl)
  have ht : (contract q V).eval z - (contract q U).eval z -
      lift p L * combine (act q z) H ∈ cvanish p m := by
    rw [eval_contract,eval_contract,combine,combine,combine,Finset.mul_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply (cvanish p m).sum_mem
    intro i _
    have hx := he.bound (compare_model A B) (by omega) (h.1 i) hm (by omega)
    rw [←sub_mul,←mul_assoc,←sub_mul,←map_sub,←map_mul,←map_sub]
    exact (cvanish p m).mul_mem_right _ (lift_small hx)
  simpa only [sub_sub_cancel] using (cvanish p m).sub_mem hc ht

lemma weight_ne (A : Field s p) : evaluate p (weight A) ≠ 0 := by
  rw [weight,map_mul]
  exact mul_ne_zero (inverse_nonzero A) A.curved

end Heat.Helmholtz.ScalarJet
