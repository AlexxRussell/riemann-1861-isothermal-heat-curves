module

public import Heat.Flows.ReducedNearby
public import Mathlib.Tactic.Module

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


abbrev Row (p : Labels) := Fin 4 → germs p
abbrev Table (p : Labels) := Fin 4 → Row p

def basis (p : Labels) (i : Fin 4) : Row p := Pi.single i 1

def cov (d : Labels) (A : Table p) (w : Row p) : Row p :=
  (fun i => diff d (w i)) + ∑ j, w j • A j

variable {d : Labels} {A B : Table p} {u v w : Row p}

lemma cov_add (d : Labels) (A : Table p) (v w : Row p) :
    cov d A (v+w) = cov d A v + cov d A w := by
  simp only [cov,Pi.add_apply,diff_add,add_smul,Finset.sum_add_distrib]
  funext i
  simp only [Pi.add_apply]
  abel

lemma cov_scale (d : Labels) (A : Table p) (f : germs p) (v : Row p) :
    cov d A (f • v) = diff d f • v + f • cov d A v := by
  simp only [cov,Pi.smul_apply,smul_eq_mul,diff_mul,mul_smul,← Finset.smul_sum]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

@[simp] lemma cov_basis (d : Labels) (A : Table p) (i : Fin 4) :
    cov d A (basis p i) = A i := by
  unfold cov basis
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same,one_smul]
    suffices (fun j => diff d (Pi.single (M := fun _ : Fin 4 => ↥(germs p)) i 1 j)) = 0 by
      rw [this,zero_add]
    funext j
    by_cases h : j = i <;> simp [h]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  · simp

@[simp] lemma cov_zero (d : Labels) (A : Table p) : cov d A 0 = 0 := by
  simp [cov]
  rfl

structure System (p : Labels) where
  horizontal : Table p
  vertical : Table p

namespace System

def dx (S : System p) := cov e₁ S.horizontal
def dy (S : System p) := cov e₂ S.vertical

variable (S : System p)

lemma dx_add (v w : Row p) : S.dx (v+w) = S.dx v + S.dx w := cov_add _ _ _ _
lemma dy_add (v w : Row p) : S.dy (v+w) = S.dy v + S.dy w := cov_add _ _ _ _
lemma dx_scale (f : germs p) (v : Row p) :
    S.dx (f • v) = X f • v + f • S.dx v := cov_scale _ _ _ _
lemma dy_scale (f : germs p) (v : Row p) :
    S.dy (f • v) = Y f • v + f • S.dy v := cov_scale _ _ _ _

def curvature (v : Row p) := S.dy (S.dx v) - S.dx (S.dy v)

lemma curvature_add (v w : Row p) : S.curvature (v+w) = S.curvature v + S.curvature w := by
  simp only [curvature,dx_add,dy_add]
  abel

lemma curvature_scale (f : germs p) (v : Row p) :
    S.curvature (f • v) = f • S.curvature v := by
  simp only [curvature,dx_scale,dy_scale,dx_add,dy_add,yx]
  module
end System

end Flat
end Reduced
end Heat.Flows
