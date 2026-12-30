module

public import Heat.Helmholtz.ShapeAxis

@[expose] public section

/-! The cylindrical branch is squared distance from a constant affine complex line. -/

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

def Cylinder (u : Q p) :=
  ∃ c d : Vec3 ℂ, d ⬝ᵥ d = 1 ∧
    let X := spatial p - fixedV p c
    u^2 = X ⬝ᵥ X - (X ⬝ᵥ fixedV p d)^2

lemma Regular.cylinder (h : Regular u) (hd : u * delta u = 1) : Cylinder u := by
  obtain ⟨D,hD,hn,he⟩ := h.cylinder_axis hd
  let T := fixedV p D
  let H := center u - (T ⬝ᵥ spatial p) • T
  have ht : T ⬝ᵥ T = 1 := by rw [show T = _ from rfl,fixed_dot,hD,map_one]
  have hc : ∀ A, move A H = 0 := by
    intro A
    have hv : move A T = 0 := move_fixed _ _
    rw [show H = _ from rfl,move_sub,move_smul,hv,smul_zero,add_zero,he,
      along_dot,hv,move_spatial,zero_dotProduct,zero_add,dotProduct_comm T A,sub_self]
  refine ⟨value H,D,hD,?_⟩
  have hx : spatial p - fixedV p (value H) = u • G u + (T ⬝ᵥ spatial p) • T := by
    rw [← constant_vector hc]
    unfold H center
    abel
  dsimp only
  rw [hx]
  change u^2 = _ - (_ ⬝ᵥ T)^2
  have hz : T ⬝ᵥ G u = 0 := hn
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (G u) T,hz,h.potential.1,ht]
  ring

end Heat.Helmholtz.Elliptic
