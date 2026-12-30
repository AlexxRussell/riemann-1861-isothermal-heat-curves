module

public import Heat.Flows.FlatRepresentative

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


def mixed (d : Labels) (A B : Labels → Array4) (i j : Fin 4) (q : Labels) :=
  step d (fun y => A y i j) q +
    (A q i 0 * B q 0 j + A q i 1 * B q 1 j + A q i 2 * B q 2 j + A q i 3 * B q 3 j)

theorem cov_germ (ha : Represents A C) (hb : Represents B H)
    (i j : Fin 4) (d : Labels) :
    ((cov d H (C i) j).val : Germ (𝓝 p) ℝ) = (mixed d A B i j : Germ (𝓝 p) ℝ) := by
  simp only [cov,Pi.add_apply,Fin.sum_univ_four,Pi.smul_apply,smul_eq_mul]
  rw [← ha.germ i j,← ha.germ i 0,← ha.germ i 1,← ha.germ i 2,← ha.germ i 3,
    ← hb.germ 0 j,← hb.germ 1 j,← hb.germ 2 j,← hb.germ 3 j]
  rfl

theorem actual_curvature (ha : Represents A S.horizontal) (hb : Represents B S.vertical)
    (h : S.parallel) :
    ∀ᶠ z in 𝓝 p, ∀ i j, mixed e₁ B A i j z = mixed e₂ A B i j z := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have he := h i
  rw [System.curvature,System.dx_basis,System.dy_basis,sub_eq_zero] at he
  apply Germ.coe_eq.mp
  rw [← cov_germ hb ha,← cov_germ ha hb]
  exact congrArg (fun w : Row p => (w j).val) he.symm

lemma component_derivative (ha : AnalyticAt ℝ A q) (d : Labels) (i j : Fin 4) :
    step d (fun y => A y i j) q = fderiv ℝ A q d i j := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => State) i)
  change fderiv ℝ (L ∘ A) q d = _
  rw [(L.hasFDerivAt.comp q ha.differentiableAt.hasFDerivAt).fderiv]
  rfl

end Flat
end Reduced
end Heat.Flows
