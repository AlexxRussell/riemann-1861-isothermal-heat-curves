module

public import Heat.Flows.FlatCovariant
public import Heat.Flows.FrobeniusFlat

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

variable {C H : Table p} {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}


def operator (A : Labels → Array4) : Labels → State →L[ℝ] State := toLin ∘ A

lemma derivative (ha : AnalyticAt ℝ A q) (d : Labels) (z : State) (i : Fin 4) :
    fderiv ℝ (operator A) q d z i + operator A q (operator B q z) i =
    ∑ j, mixed d A B i j q * z j := by
  rw [operator,(toLin.hasFDerivAt.comp q ha.differentiableAt.hasFDerivAt).fderiv]
  change toLin (fderiv ℝ A q d) z i + toLin (A q) (toLin (B q) z) i = _
  simp only [action,Fin.sum_univ_four,mixed,component_derivative ha]
  ring

lemma compatibility (ha : AnalyticAt ℝ A q) (hb : AnalyticAt ℝ B q)
    (h : ∀ i j, mixed e₁ B A i j q = mixed e₂ A B i j q) :
    Frobenius.Flat (operator A) (operator B) q := by
  refine ⟨(toLin.analyticAt _).comp ha,(toLin.analyticAt _).comp hb,?_⟩
  intro z
  funext i
  rw [Pi.add_apply,Pi.add_apply,Frobenius.left,Frobenius.right,derivative hb,derivative ha]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

theorem analytic_flat (ha : Represents A S.horizontal) (hb : Represents B S.vertical)
    (h : S.parallel) : ∀ᶠ q in 𝓝 p, Frobenius.Flat (operator A) (operator B) q := by
  filter_upwards [ha.analytic.eventually_analyticAt,hb.analytic.eventually_analyticAt,
    actual_curvature ha hb h] with z h₁ h₂ he
  exact compatibility h₁ h₂ he

end Flat
end Reduced
end Heat.Flows
