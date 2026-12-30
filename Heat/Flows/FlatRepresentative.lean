module

public import Heat.Flows.FlatCriterion
public import Heat.Flows.ReducedLaw

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}


abbrev State := Fin 4 → ℝ
abbrev Array4 := Fin 4 → State

def toLin : Array4 →L[ℝ] State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun v i => ∑ j, A i j * v j
          map_add' := fun v w => by funext i; simp [mul_add,Finset.sum_add_distrib]
          map_smul' := fun t v => by funext i; simp [Finset.mul_sum,mul_left_comm] }
      map_add' := fun A B => by
        apply ContinuousLinearMap.ext
        intro v
        funext i
        change (∑ j, (A i j + B i j)*v j) = (∑ j, A i j*v j) + ∑ j, B i j*v j
        simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun t A => by
        apply ContinuousLinearMap.ext
        intro v
        funext i
        change (∑ j, t*A i j*v j) = t * ∑ j, A i j*v j
        simp [Finset.mul_sum,mul_assoc] }

lemma action (A : Array4) (v : State) (i : Fin 4) :
    toLin A v i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 :=
  Fin.sum_univ_four (fun j => A i j * v j)

structure Represents (A : Labels → Array4) (C : Table p) : Prop where
  analytic : AnalyticAt ℝ A p
  eq : ∀ i j, atGerm (fun z => A z i j) p = C i j

variable {C H : Table p} {A B : Labels → Array4}

theorem representative (C : Table p) : ∃ A, Represents A C := by
  choose G ha hg using fun i j => rep (C i j)
  refine ⟨fun q i j => G i j q,analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr fun j => ha i j,fun i j => ?_⟩
  exact (germ_eq (ha i j)).trans (hg i j)

lemma Represents.entry (h : Represents A C) (i j : Fin 4) :
    AnalyticAt ℝ (fun q => A q i j) p := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h.analytic i) j

lemma Represents.germ (h : Represents A C) (i j : Fin 4) :
    Bivariate.atPoint (h.entry i j) = C i j := (germ_eq _).symm.trans (h.eq i j)

end Flat
end Reduced
end Heat.Flows
