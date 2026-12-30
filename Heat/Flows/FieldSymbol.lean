module

public import Heat.Flows.FieldOrdinary
public import Mathlib.Tactic.NoncommRing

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


open Matrix
variable {A B : RealTable} {x y : RealRow} {n : ℕ}
    {U : Set Labels}


lemma axis_mul (i : Fin 4) (A : RealTable) : axis i ᵥ* A = A i :=
  single_one_vecMul _ _

lemma odd_axes (h : x 0 = 0 ∧ x 3 = 0) : x = x 1 • axis 1 + x 2 • axis 2 := by
  funext i
  fin_cases i <;> simp [axis,h.1,h.2]

lemma Ordinary.identity (h : Ordinary T S p A B) (hc : A * B = B * A)
    (hx : x 0 = 0 ∧ x 3 = 0) :
    ∃ a b : ℝ, a • (x ᵥ* A ᵥ* A) + b • (x ᵥ* A ᵥ* B) = x := by
  obtain ⟨a,b,ht⟩ := h.trace
  let M := a • (A*A) + b • (A*B)
  have h₀ : axis 0 ᵥ* M = axis 0 := by
    unfold M
    rw [hc,vecMul_add,vecMul_smul,vecMul_smul,← vecMul_vecMul,← vecMul_vecMul,axis_mul,axis_mul,
      h.left,h.right,axis_mul,axis_mul,ht]
  have ha : A*M = M*A := by
    unfold M
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc A B,← hc]
  have hb : B*M = M*B := by
    unfold M
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc B A,← Matrix.mul_assoc B A,← hc,
      Matrix.mul_assoc A B,← hc,Matrix.mul_assoc,Matrix.mul_assoc]
  have he (D : RealTable) (hd : D*M = M*D) : D 0 ᵥ* M = D 0 := by
    rw [← axis_mul 0 D,vecMul_vecMul,hd,← vecMul_vecMul,h₀]
  have h₁ := he A ha
  have h₂ := he B hb
  rw [h.left] at h₁
  rw [h.right] at h₂
  have hm : x ᵥ* M = x := by
    rw [odd_axes hx,add_vecMul,smul_vecMul,smul_vecMul,h₁,h₂]
  exact ⟨a,b,by simpa only [M,vecMul_add,vecMul_smul,vecMul_vecMul] using hm⟩

end Field
end Spectral
end Heat.Flows
