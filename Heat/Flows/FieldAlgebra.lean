module

public import Heat.Flows.FieldDegree

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

variable {F H : Family} {G J : Poly p} {t : ℝ}


namespace Presented

lemma const (p : Labels) (r : ℝ) : Presented p (fun _ => C r) (C (scalar p r)) :=
  .lift analyticAt_const

lemma zero (p : Labels) : Presented p 0 0 := by
  have h := const p 0
  rw [show scalar p 0 = 0 from rfl,map_zero,map_zero] at h
  exact h

lemma one (p : Labels) : Presented p 1 1 := by
  have h := const p 1
  rw [show scalar p 1 = 1 from rfl,map_one,map_one] at h
  exact h

lemma neg (h : Presented p F G) : Presented p (-F) (-G) := by
  have hh := (const p (-1)).mul h
  rw [show scalar p (-1) = -1 from rfl,map_neg,map_neg,map_one,map_one] at hh
  erw [neg_one_mul G] at hh
  exact hh.congr (Eventually.of_forall fun _ => neg_one_mul _)

lemma sub (h : Presented p F G) (k : Presented p H J) : Presented p (F-H) (G-J) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

lemma sum {ι : Type*} (s : Finset ι) {F : ι → Family} {G : ι → Poly p}
    (h : ∀ i, Presented p (F i) (G i)) : Presented p (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact zero p
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h i).add ih

end Presented

end Field
end Spectral
end Heat.Flows
