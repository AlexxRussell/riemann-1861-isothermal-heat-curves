module

public import Heat.Flows.ConnectionStandard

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


namespace Connection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E} {r s : PolyRow} {F : Family} {a : ℝ}


def test (Z : E →L[ℝ] E) (p : Labels) (w : Data E) : PolyRow →+ E where
  toFun r := observe Z r p w
  map_add' := fun _ _ => by
    simp only [observe_apply,Pi.add_apply,map_add,add_apply,Finset.sum_add_distrib]
  map_zero' := by simp [observe_apply]

lemma test_scale (Z : E →L[ℝ] E) (w : Data E) (F : Family) (r : PolyRow) (p : Labels) :
    test Z p w (F • r) = aeval Z (F p) (test Z p w r) := by
  change observe Z _ _ _ = aeval Z (F p) (observe Z r p w)
  simp only [observe_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,map_mul,map_sum]
  rfl

lemma test_const (Z : E →L[ℝ] E) (w : Data E) (f : Labels → ℝ) (r : PolyRow) (p : Labels) :
    test Z p w (lift f • r) = f p • test Z p w r := by
  rw [test_scale,lift,apply_C]
  rfl

lemma test_unit (Z : E →L[ℝ] E) (w : Data E) (i : Fin 4) (p : Labels) :
    test Z p w (unitRow Family i) = w i := by
  change observe Z _ _ _ = _
  rw [observe_apply,Finset.sum_eq_single i]
  · rw [unitRow,Pi.single_eq_same,Pi.one_apply,map_one]
    rfl
  · intro j _ hj
    rw [unitRow,Pi.single_eq_of_ne hj,Pi.zero_apply,map_zero]
    rfl
  simp


end Connection
end Field
end Spectral
end Heat.Flows
