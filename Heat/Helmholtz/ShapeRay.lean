module

public import Heat.Helmholtz.ShapeProjection

@[expose] public section

/-! Nonzero variation supplies a regular isotropic direction even at the marked point in both repeated-curvature cases. -/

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

def vertical (u : Q p) := realV (transverse u)
def testVector (u : Q p) := realV (Line.grad u.im)

lemma derivative_im (u : Q p) (U : Umbilic.Vec p) :
    (move (realV U) (G u) ⬝ᵥ testVector u).im =
      Umbilic.transport U (Line.grad u.im) ⬝ᵥ Line.grad u.im := by
  have hh (i : Fin 3) : (move (realV U) (G u) i).im = Umbilic.transport U (Line.grad u.im) i :=
    (along_components U (G u i)).2
  simp only [dotProduct,Fin.sum_univ_three,QuadraticAlgebra.im_add,imag_mul,hh]
  simp only [testVector,realV,emb_im,emb_re,mul_zero,zero_add]

lemma Regular.active (h : Regular u) : IsUnit (move (vertical u) (G u) ⬝ᵥ testVector u) := by
  apply unit
  intro he
  have hd := congrArg Complex.im he
  rw [ev_im,vertical,derivative_im,Complex.zero_im] at hd
  have hn := (h.varying.map (evaluate p)).ne_zero
  rw [Umbilic.speed,Umbilic.walk_dot,dotProduct_comm (Line.grad u.im),map_add,hd,zero_add] at hn
  exact hn rfl

lemma Regular.focal_active (h : Regular u) (hu : IsUnit u) :
    IsUnit (move (vertical u) (center u) ⬝ᵥ testVector u) := by
  have hv : vertical u ⬝ᵥ G u = 0 := tangent_kills u
  have hz : vertical u ⬝ᵥ testVector u = 0 := by
    rw [vertical,testVector,real_dot,show transverse u ⬝ᵥ Line.grad u.im = 0 from
      Singular.direction_right u.re u.im,map_zero]
  rw [move_center,plane,hv,zero_smul,sub_zero,sub_dotProduct,hz,zero_sub,smul_dotProduct,
    smul_eq_mul]
  exact (hu.mul h.active).neg

lemma Regular.flat_ray (h : Regular u) (hd : delta u = 0) :
    UnitRay (G u) (testVector u) (move (vertical u) (G u)) := by
  refine ⟨⟨h.active,h.tangent.normal _,?_,?_⟩,h.potential.1,h.tangent.symmetric⟩
  · have he : move (vertical u) (G u) ⬝ᵥ move (vertical u) (G u) =
        move (move (vertical u) (G u)) (G u) ⬝ᵥ vertical u := h.tangent.symmetric _ _
    rw [he,h.nilpotent hd,zero_dotProduct]
  rw [h.nilpotent hd,dotProduct_zero]

lemma Regular.focal_ray (h : Regular u) (hu : IsUnit u) (hd : u*delta u = 2) :
    UnitRay (G u) (testVector u) (move (vertical u) (center u)) := by
  let L := move (vertical u) (center u)
  have ht : L ⬝ᵥ G u = 0 := h.center_tangent.normal _
  have hn : L ⬝ᵥ L = 0 := by
    have he : L ⬝ᵥ L = move L (center u) ⬝ᵥ vertical u := h.center_tangent.symmetric _ _
    rw [he,h.focal_nilpotent hd,zero_dotProduct]
  refine ⟨⟨h.focal_active hu,ht,hn,?_⟩,h.potential.1,h.tangent.symmetric⟩
  have he : L ⬝ᵥ move L (center u) = 0 := by rw [h.focal_nilpotent hd,dotProduct_zero]
  rw [move_center,plane,ht,zero_smul,sub_zero,dotProduct_sub,hn,dotProduct_smul,
    smul_eq_mul,zero_sub,neg_eq_zero] at he
  exact hu.mul_left_cancel (by rw [mul_zero];exact he)

end Heat.Helmholtz.Elliptic
