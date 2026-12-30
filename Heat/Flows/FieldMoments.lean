module

public import Heat.Flows.FieldConstant
public import Heat.Flows.CyclicWitness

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


open Frobenius FiniteHeat
variable {d : P} {l : Form} {u w : Vec} {N : Space} {T S : PolyMatrix} {J K : Segment}


def signs (d : P) : Coeff d.natDegree :=
  fun i => -(d.coeff i.val) / d.leadingCoeff

def moments (l : Form) (n : ℕ) : Vec →ₗ[ℝ] Coeff n where
  toFun := fun x i => l ((Polynomial.X ^ i.val : P) • x)
  map_add' := fun _ _ => funext fun i => by simp [smul_add]
  map_smul' := fun c x => funext fun i => by
    rw [smul_comm (_ : P) c,map_smul]
    rfl

lemma annihilate (h : Killed N d l) (x : Vec) :
    (∑ i ∈ Finset.range d.natDegree, d.coeff i * l ((Polynomial.X^i : P) • x)) +
      d.leadingCoeff * l ((Polynomial.X^d.natDegree : P) • x) = 0 := by
  have he := h.kill x
  have hs (c : ℝ) (y : Vec) : Polynomial.C c • y = c • y :=
    IsScalarTower.algebraMap_smul P c y
  rw [d.as_sum_range_C_mul_X_pow] at he
  rw [Finset.sum_range_succ] at he
  simp only [add_smul,Finset.sum_smul,mul_smul,hs,map_add,map_sum,map_smul,smul_eq_mul] at he
  exact he

lemma recurrence (hd : d ≠ 0) (h : Killed N d l) (x : Vec) :
    l ((Polynomial.X ^ d.natDegree : P) • x) =
      ∑ i, signs d i * moments l d.natDegree x i := by
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hd)
  rw [Finset.mul_sum]
  have h₁ (i : Fin d.natDegree) : d.leadingCoeff * (signs d i * moments l d.natDegree x i) =
      -(d.coeff i.val * l ((Polynomial.X ^ i.val : P) • x)) := by
    rw [←mul_assoc,signs,mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hd),neg_mul]
    rfl
  simp_rw [h₁]
  rw [Finset.sum_neg_distrib,Fin.sum_univ_eq_sum_range
    (fun i => d.coeff i * l ((Polynomial.X ^ i : P) • x))]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact annihilate h x)

end Field
end Spectral
end Heat.Flows
