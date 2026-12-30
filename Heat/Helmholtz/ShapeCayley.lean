module

public import Heat.Helmholtz.ShapeTrace

@[expose] public section

/-! The two-dimensional characteristic equation without dividing by either principal curvature. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

variable {P R : V p} {α β γ : Q p}

variable {q : Q p} {J : Module.End (Q p) (V p)}

lemma PlaneFrame.diagonal (hf : PlaneFrame N P R q) (h : Tangent N J)
    (h₁ : J P = α • P + β • R) (h₂ : J R = β • P + γ • R) :
    trace3 J = α+γ := by
  rw [hf.trace h,h₁,h₂,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct,dotProduct_comm P R,hf.left,hf.norm]
  simp only [smul_eq_mul]
  linear_combination (α+γ)*hf.inv

lemma matrix_square (h₁ : J P = α • P + β • R) (h₂ : J R = β • P + γ • R) :
    (J.comp J) P = (α^2+β^2) • P + (α*β+β*γ) • R ∧
    (J.comp J) R = (α*β+β*γ) • P + (β^2+γ^2) • R := by
  constructor <;> rw [LinearMap.comp_apply]
  · rw [h₁,map_add,map_smul,map_smul,h₁,h₂]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [h₂,map_add,map_smul,map_smul,h₁,h₂]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma PlaneFrame.cayley (hf : PlaneFrame N P R q) (h : Tangent N J) (A : V p) :
    (2 : Q p) • J (J A) - (2*trace3 J) • J A =
      (trace3 (J.comp J) - trace3 J ^ 2) • plane N A := by
  obtain ⟨α,β,γ,h₁,h₂⟩ := hf.matrix h
  obtain ⟨h₁',h₂'⟩ := matrix_square h₁ h₂
  rw [hf.diagonal h h₁ h₂,hf.diagonal h.square h₁' h₂',← LinearMap.comp_apply,
    hf.apply h.square A,hf.apply h A,hf.toPlane,h₁',h₂',h₁,h₂]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Heat.Helmholtz.Elliptic
