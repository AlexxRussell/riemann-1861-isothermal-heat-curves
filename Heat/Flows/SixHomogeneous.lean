module

public import Heat.Flows.SixDrop

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

/-- Homogeneous parts, with symmetric coefficients in the mixed terms. -/
def quadratic {R : Type} [CommRing R] (a b d x y : R) :=
  a*x*x + 2*b*x*y + d*y*y

def cubic {R : Type} [CommRing R] (a b d e x y : R) :=
  a*x*x*x + 3*b*x*x*y + 3*d*x*y*y + e*y*y*y

def part₂ (p : Labels) (a b d : ℝ) :=
  quadratic (c p a) (c p b) (c p d) (label p 0) (label p 1)

def part₃ (p : Labels) (a b d e : ℝ) :=
  cubic (c p a) (c p b) (c p d) (c p e) (label p 0) (label p 1)

@[simp] lemma diff_three (v : Labels) : diff v (3 : germs p) = 0 := by
  rw [show (3 : germs p) = 2+1 by ring,diff_add,diff_two,diff_one,zero_add]

lemma hessian₂ (a b d : ℝ) :
    X (X (part₂ p a b d)) = c p (2*a) ∧
    X (Y (part₂ p a b d)) = c p (2*b) ∧
    Y (Y (part₂ p a b d)) = c p (2*d) := by
  simp only [part₂,quadratic,X,Y,diff_add,diff_mul,diff_two,diff_c,X_left,X_right,Y_left,
    Y_right,zero_mul,mul_zero,zero_add,add_zero,mul_one,map_mul,map_ofNat]
  refine ⟨by ring,by trivial,by ring⟩

lemma hessian₃ (a b d e : ℝ) :
    X (X (part₃ p a b d e)) = c p (6*a)*label p 0+c p (6*b)*label p 1 ∧
    X (Y (part₃ p a b d e)) = c p (6*b)*label p 0+c p (6*d)*label p 1 ∧
    Y (Y (part₃ p a b d e)) = c p (6*d)*label p 0+c p (6*e)*label p 1 := by
  simp only [part₃,cubic,X,Y,diff_add,diff_mul,diff_three,diff_c,X_left,X_right,Y_left,
    Y_right,zero_mul,mul_zero,zero_add,add_zero,mul_one,map_mul,map_ofNat]
  refine ⟨by ring,by ring,by ring⟩

lemma third₃ (a b d e : ℝ) :
    X (X (X (part₃ p a b d e))) = c p (6*a) ∧ X (X (Y (part₃ p a b d e))) = c p (6*b) ∧
    X (Y (Y (part₃ p a b d e))) = c p (6*d) ∧ Y (Y (Y (part₃ p a b d e))) = c p (6*e) := by
  obtain ⟨hx,hm,hy⟩ := hessian₃ (p := p) a b d e
  rw [hx,hm,hy]
  simp [X,Y]

end Six
end Heat.Flows
