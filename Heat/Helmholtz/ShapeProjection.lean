module

public import Heat.Helmholtz.ShapeCenter

@[expose] public section

/-! The focal derivative is a projector for cylindrical drift and is square-zero for spherical drift. -/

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

lemma Regular.center_square (h : Regular u) (hd : u*delta u = 1 ∨ u*delta u = 2) (A : V p) :
    move (move A (center u)) (center u) = (2-u*delta u) • move A (center u) := by
  have h₀ : along (G u) (u*delta u) = 0 := by
    rcases hd with hd|hd
    · rw [hd,along_one]
    rw [hd,along_two]
  have h₁ : along (G u) u = 1 := h.potential.1
  rw [along_mul,h₁,one_mul] at h₀
  have h₂ : (u*delta u-1)*(u*delta u-2) = 0 := by
    rcases hd with hd|hd <;> rw [hd] <;> ring
  apply twice_cancel
  rw [h.center_twice,move_center]
  funext i
  have he := congrFun (h.trace A) i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  linear_combination u^2*he - (u* (plane (G u) A i))*h₀ - (plane (G u) A i)*h₂

lemma Regular.projector (h : Regular u) (hd : u*delta u = 1) (A : V p) :
    move (move A (center u)) (center u) = move A (center u) := by
  rw [h.center_square (.inl hd),hd,show (2 : Q p)-1 = 1 by ring,one_smul]

lemma Regular.focal_nilpotent (h : Regular u) (hd : u*delta u = 2) (A : V p) :
    move (move A (center u)) (center u) = 0 := by
  rw [h.center_square (.inr hd),hd,sub_self,zero_smul]

end Heat.Helmholtz.Elliptic
