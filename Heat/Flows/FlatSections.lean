module

public import Heat.Flows.FlatAnalytic
public import Heat.Flows.FrobeniusExistence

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

variable {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}
    {M N : Law} {w : Labels → State}


def slot (w : Labels → State) (i : Fin 4) := fun z => w z i

lemma grad_slot (h : DifferentiableAt ℝ w q) (d : Labels) (i : Fin 4) :
    step d (slot w i) q = fderiv ℝ w q d i := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  change fderiv ℝ (L ∘ w) q d = _
  rw [(L.hasFDerivAt.comp q h.hasFDerivAt).fderiv]
  rfl

def Carried (A B : Labels → Array4) (w : Labels → State) (z : Labels) :=
  Frobenius.Parallel (operator A) (operator B) z w

lemma Carried.smooth (h : Carried A B w q) (i : Fin 4) (k : ℕ) :
    ContDiffAt ℝ k (slot w i) q := contDiffAt_pi.mp (h.1 k) i

lemma Carried.x (h : Carried A B w q) (i : Fin 4) :
    step e₁ (slot w i) q = toLin (A q) (w q) i := by
  rw [grad_slot ((h.1 1).differentiableAt (by simp)),h.2.1]
  rfl

lemma Carried.y (h : Carried A B w q) (i : Fin 4) :
    step e₂ (slot w i) q = toLin (B q) (w q) i := by
  rw [grad_slot ((h.1 1).differentiableAt (by simp)),h.2.2]
  rfl

theorem parallel_sections (ha : Represents A S.horizontal) (hb : Represents B S.vertical)
    (h : S.parallel) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ v : State, ∃ w : Labels → State, w p = v ∧
      (∀ z ∈ U, Carried A B w z) ∧ ∀ u : Labels → State, u p = v →
      (∀ z ∈ U, Carried A B u z) → EqOn u w U :=
  Frobenius.local_solution (analytic_flat ha hb h)

end Flat
end Reduced
end Heat.Flows
