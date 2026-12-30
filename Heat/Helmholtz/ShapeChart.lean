module

public import Heat.Helmholtz.ShapeHarmonic

@[expose] public section

/-! The two orientations of the standard quadratic chart cover every nonzero complex null direction. -/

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

def Orientation (ι : Q p) := ι = imag p ∨ ι = -imag p
def ruling (ι z : Q p) : V p := ![1-z^2,ι*(1+z^2),2*z]
def ruling' (ι z : Q p) : V p := ![-2*z,2*ι*z,2]

variable {ι : Q p}

lemma Orientation.sq (h : Orientation ι) : ι^2 = -1 := by
  rcases h with rfl|rfl
  · exact imag_sq _
  rw [neg_sq,imag_sq]

lemma Orientation.fixed (h : Orientation ι) (A : V p) : along A ι = 0 := by
  rcases h with rfl|rfl
  · rw [along,G_imag,dotProduct_zero]
  rw [along_neg,along,G_imag,dotProduct_zero,neg_zero]

lemma Orientation.null (h : Orientation ι) (z : Q p) : ruling ι z ⬝ᵥ ruling ι z = 0 := by
  simp only [ruling,dotProduct,Fin.sum_univ_three,Matrix.cons_val]
  linear_combination (1+z^2)^2*h.sq

lemma Orientation.normalized (h : Orientation ι) (z : Q p) :
    ruling ι z 0 - ι*ruling ι z 1 = 2 := by
  simp only [ruling,Matrix.cons_val]
  linear_combination -(1+z^2)*h.sq

lemma Orientation.nonzero (h : Orientation ι) (z : Q p) : value (ruling ι z) ≠ 0 := by
  intro hz
  have he := congrArg (ev p) (h.normalized z)
  rw [map_sub,map_mul,map_ofNat,show ev p (ruling ι z 0) = 0 from congrFun hz 0,
    show ev p (ruling ι z 1) = 0 from congrFun hz 1] at he
  norm_num at he

lemma Orientation.variation (h : Orientation ι) (z : Q p) (A : V p) :
    move A (ruling ι z) = along A z • ruling' ι z := by
  funext i
  fin_cases i <;> simp [move,ruling,ruling',smul_eq_mul,
    along_add,along_one,along_sub,along_mul,along_two,along_sq,h.fixed] <;> ring

end Heat.Helmholtz.Elliptic
