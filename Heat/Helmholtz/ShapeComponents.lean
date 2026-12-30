module

public import Heat.Helmholtz.ShapeCoordinate

@[expose] public section

/-! The Cauchy-Riemann equations are equivalent to complex gradient proportionality in null coordinates. -/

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

open Flows.Hol (coords harmonicAt gradC)
open Bivariate (step)

variable {q : Labels} {j : ℂ → ℂ} {w₀ : ℂ} {R : Labels → ℝ} {σ : ℝ}

open Recovery (pull pull_at table table_at table_tracks binary)

variable {x y : Scalar} {d : ℂ → ℂ}

lemma complex_components :
    G f = g • G u ↔
    Line.grad f.re = g.re • Line.grad u.re + (-g.im) • Line.grad u.im ∧
    Line.grad f.im = g.im • Line.grad u.re + g.re • Line.grad u.im := by
  constructor
  · intro h
    constructor
    · funext i
      have he := congrArg QuadraticAlgebra.re (congrFun h i)
      simp only [Pi.smul_apply,smul_eq_mul,G_re,G_im,real_mul] at he
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination he
    funext i
    have he := congrArg QuadraticAlgebra.im (congrFun h i)
    simp only [Pi.smul_apply,smul_eq_mul,G_re,G_im,imag_mul] at he
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination he
  rintro ⟨hr,hi⟩
  funext i
  apply eq
  · simp only [Pi.smul_apply,smul_eq_mul,G_re,G_im,real_mul,hr,Pi.add_apply]
    ring
  simp only [Pi.smul_apply,smul_eq_mul,G_re,G_im,imag_mul,hi,Pi.add_apply]
  ring

lemma ComplexCoordinate.unique (h : ComplexCoordinate u) {r s t v : germs p}
    (he : r • Line.grad u.re + s • Line.grad u.im = t • Line.grad u.re + v • Line.grad u.im) :
    r = t ∧ s = v := by
  have ho : Line.grad u.re ⬝ᵥ Line.grad u.im = 0 := h.square.2
  have hn : Line.grad u.re ⬝ᵥ Line.grad u.re = Umbilic.speed u.im := h.square.1
  have hr := congrArg (fun X => X ⬝ᵥ Line.grad u.re) he
  have hi := congrArg (fun X => X ⬝ᵥ Line.grad u.im) he
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (Line.grad u.im)
    (Line.grad u.re),ho,hn,mul_zero,zero_add,add_zero] at hr hi
  exact ⟨h.nonzero.mul_right_cancel hr,h.nonzero.mul_right_cancel hi⟩

lemma basic_components (he : G f = g • G u) :
    walk (transverse u) f.re = 0 ∧ walk (transverse u) f.im = 0 := by
  have hv : along (realV (transverse u)) f = 0 := by
    rw [along,he,dotProduct_smul,show realV (transverse u) ⬝ᵥ G u = 0 from tangent_kills u,
      smul_zero]
  have hh := along_components (transverse u) f
  rw [hv,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] at hh
  exact ⟨hh.1.symm,hh.2.symm⟩

end Heat.Helmholtz.Elliptic
