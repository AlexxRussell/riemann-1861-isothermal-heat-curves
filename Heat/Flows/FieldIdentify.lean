module

public import Heat.Flows.FieldTransport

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

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


variable {S : PolyMatrix} {W : GermTable p}


open scoped ContDiff
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E}



open Frobenius
variable {d : P} {J K : Segment}


lemma intertwine {B : Type} [AddCommGroup B] [Module ℝ B] [Module P B]
    [IsScalarTower ℝ P B] {f : B →ₗ[ℝ] E} (hf : ∀ x, f ((Polynomial.X : P) • x) = Z (f x))
    (a : P) (x : B) : f (a • x) = aeval Z a (f x) := by
  induction a using Polynomial.induction_on with
  | C c =>
    have he : Polynomial.C c • x = c • x := IsScalarTower.algebraMap_smul P c x
    rw [he,map_smul,apply_C]
    rfl
  | add a b ha hb =>
    rw [add_smul,map_add,ha,hb,map_add]
    rfl
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ Polynomial.X,mul_smul,hf,ih,
      map_mul (aeval Z) Polynomial.X,aeval_X]
    rfl

def identify (e : Residue d ≃ₗ[ℝ] E) : Data E ≃ₗ[ℝ] (Vec →ₗ[P] Residue d) :=
  (LinearEquiv.piCongrRight fun _ : Fin 4 => e.symm).trans ((Pi.basisFun P (Fin 4)).constr ℝ)

lemma identify_value (e : Residue d ≃ₗ[ℝ] E) (w : Data E) (x : Vec) :
    identify e w x = ∑ i, x i • e.symm (w i) := by
  change (Pi.basisFun P (Fin 4)).constr ℝ (fun i => e.symm (w i)) x = _
  rw [Basis.constr_apply_fintype,Pi.basisFun_equivFun]
  rfl

end Field
end Spectral
end Heat.Flows
