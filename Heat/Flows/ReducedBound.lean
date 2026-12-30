module

public import Heat.Flows.ReducedSix

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : Coeff p} {R : Residual p} {J : Ideal (germs p)}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]


def read (e : TwoSheet.Model V p) (R : Residual p) : V →ₗ[ℝ] Fin 6 → ℝ where
  toFun v := datum R (e.expr v)
  map_add' := by
    intro v w
    rw [e.add]
    funext i
    fin_cases i <;> simp [datum,X,Y]
    ring
  map_smul' := by
    intro c v
    rw [e.scale]
    funext i
    fin_cases i <;> simp [datum,X,Y]
    ring

theorem bound (e : TwoSheet.Model V p)
    (hu : evaluate p (D.resultant R.r R.s) ≠ 0)
    (hd : ∀ v, D.transverse (e.expr v) = 0)
    (hR : ∀ v, R.act (e.expr v) = 0) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 6 := by
  have hi : Function.Injective (read e R) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun v h => e.separates _ (zero_datum (hd v) (hR v) hu h)
  refine ⟨FiniteDimensional.of_injective _ hi,?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem rank_six (e : TwoSheet.Model V p) (A : Module.End ℝ V)
    (hu : evaluate p (D.resultant (D.Rop L).r (D.Rop L).s) ≠ 0)
    (hd : ∀ v, D.transverse (e.expr v) = 0)
    (hl : ∀ v, e.expr (A v) = L.op (e.expr v)) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 6 :=
  bound e hu hd fun v => Coeff.constraint (hd v) (by rw [← hl];exact hd _)

end Reduced
end Heat.Flows
