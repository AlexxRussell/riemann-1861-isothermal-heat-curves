module

public import Heat.Helmholtz.ShapeConst

@[expose] public section

/-! A symmetric projector which is the derivative of a vector field is constant. A fully symmetric third tensor cannot mix two eigenspaces in every pair of slots. -/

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

def cubic (C A B D : V p) :=
  (move A (move B C) - move (move A B) C) ⬝ᵥ D

lemma cubic_swap (C A B D : V p) : cubic C A B D = cubic C B A D := by
  have hh := flat A B C
  rw [move_sub_left] at hh
  have he := congrArg (fun v => v ⬝ᵥ D) hh
  simp only [cubic,sub_dotProduct] at he ⊢
  linear_combination he

lemma Closed.cubic (h : Closed C) (A B D : V p) : cubic C A B D = cubic C A D B := by
  have hh := congrArg (along A) (h B D)
  rw [along_dot,along_dot,h B (move A D),h D (move A B)] at hh
  simp only [Elliptic.cubic,sub_dotProduct]
  linear_combination hh

structure Projector (C : V p) : Prop where
  symmetric : Closed C
  idem : ∀ A, move (move A C) C = move A C

lemma Projector.relation (h : Projector C) (A B D : V p) :
    cubic C A B D = cubic C A (move B C) D + cubic C A B (move D C) := by
  have ht (X : V p) : move X C ⬝ᵥ move D C = move X C ⬝ᵥ D := by
    rw [dotProduct_comm,h.symmetric,h.idem]
  simp only [cubic,sub_dotProduct,h.idem]
  rw [ht,dotProduct_comm (move A (move B C)) (move D C),h.symmetric D]
  ring

lemma Projector.same (h : Projector C) (A B D : V p) :
    cubic C A (move B C) D = cubic C (move A C) B D := by
  have h₁ := h.relation A B D
  have h₂ := h.relation B A D
  rw [cubic_swap C B A,cubic_swap C B A,cubic_swap C B (move A C)] at h₂
  exact add_right_cancel (h₁.symm.trans h₂)

lemma Projector.zero (h : Projector C) (A B D : V p) : cubic C A B D = 0 := by
  have h₀ (B D : V p) : cubic C (move A C) B D = 0 := by
    have he := h.relation (move A C) B D
    rw [h.same,h.idem,h.symmetric.cubic (move A C) B (move D C),h.same,h.idem,
      h.symmetric.cubic (move A C) D B] at he
    linear_combination -he
  rw [h.relation,h.same,h.symmetric.cubic A B (move D C),h.same,h₀,h₀,zero_add]

lemma Projector.constant (h : Projector C) (A B : V p) :
    move A (move B C) = move (move A B) C :=
  sub_eq_zero.mp (dotProduct_eq_zero_iff.mp (h.zero A B))

end Heat.Helmholtz.Elliptic
