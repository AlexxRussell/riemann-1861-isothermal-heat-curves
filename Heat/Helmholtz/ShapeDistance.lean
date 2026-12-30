module

public import Heat.Helmholtz.ShapeCylinder

@[expose] public section

/-! Direct verification of the complex line distance equations. -/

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

lemma equal_vectors (h : ∀ X, X ⬝ᵥ A = X ⬝ᵥ B) : A = B := by
  funext i
  simpa only [base_dot] using h (base p i)

lemma divg_sub (A B : V p) : divg (A-B) = divg A - divg B := by
  simp only [divg,Pi.sub_apply,G_sub,Finset.sum_sub_distrib]

lemma divg_spatial (p : Point) : divg (spatial p) = 3 := by
  rw [divg_eq]
  simp [move_spatial,base]

lemma divg_fixed (p : Point) (c : Vec3 ℂ) : divg (fixedV p c) = 0 := by
  rw [divg_eq]
  simp [move_fixed]

lemma distance_speed (hu : IsUnit u) (he : u • G u = A) (hs : u^2 = A ⬝ᵥ A) :
    G u ⬝ᵥ G u = 1 := by
  rw [← he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hs
  apply (hu.pow 2).mul_left_cancel
  linear_combination -hs

lemma distance_trace (he : u • G u = A) (hs : G u ⬝ᵥ G u = 1) :
    u * delta u = divg A - 1 := by
  rw [← he,divg_smul,along,hs,delta]
  ring

lemma Cylinder.equations (h : Cylinder u) (hu : IsUnit u) :
    G u ⬝ᵥ G u = 1 ∧ u * delta u = 1 := by
  obtain ⟨c,d,hd,h⟩ := h
  let X := spatial p - fixedV p c
  let T := fixedV p d
  change u^2 = X ⬝ᵥ X - (X ⬝ᵥ T)^2 at h
  have hx (A : V p) : move A X = A := by
    rw [show X = _ from rfl,move_sub,move_spatial,move_fixed,sub_zero]
  have ht (A : V p) : move A T = 0 := move_fixed _ _
  have hh : T ⬝ᵥ T = 1 := by rw [show T = _ from rfl,fixed_dot,hd,map_one]
  have he : u • G u = X - (X ⬝ᵥ T) • T := by
    apply equal_vectors
    intro A
    have hv := congrArg (along A) h
    rw [along_sq,along_sub,along_norm,along_sq,along_dot,hx,ht,dotProduct_zero,add_zero,
      along] at hv
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    apply (two p).mul_left_cancel
    linear_combination hv
  have hs := distance_speed hu he (by
    rw [h]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm T X,hh]
    ring)
  refine ⟨hs,?_⟩
  rw [distance_trace he hs,divg_sub,divg_smul,along_dot,hx,ht,hh,dotProduct_zero,
    show divg T = 0 from divg_fixed _ _,show X = _ from rfl,divg_sub,divg_spatial,divg_fixed]
  ring

end Heat.Helmholtz.Elliptic
