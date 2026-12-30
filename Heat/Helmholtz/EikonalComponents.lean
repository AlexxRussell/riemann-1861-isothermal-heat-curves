module

public import Heat.Helmholtz.EikonalPotential

@[expose] public section

/-! The real and imaginary parts of the unit potential give an invertible change of labels. -/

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

lemma Basic.re (h : Basic X f) : walk X.field f.re = 0 := by
  have hh := congrArg QuadraticAlgebra.re h
  simp only [along,vert,realV,dotProduct,Fin.sum_univ_three,QuadraticAlgebra.re_add,
    QuadraticAlgebra.re_zero,real_mul,G_re,G_im,emb_re,emb_im,zero_mul,sub_zero] at hh
  simpa only [walk,dotProduct,Fin.sum_univ_three] using hh

lemma Basic.im (h : Basic X f) : walk X.field f.im = 0 := by
  have hh := congrArg QuadraticAlgebra.im h
  simp only [along,vert,realV,dotProduct,Fin.sum_univ_three,QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_zero,imag_mul,G_re,G_im,emb_re,emb_im,zero_mul,add_zero] at hh
  simpa only [walk,dotProduct,Fin.sum_univ_three] using hh

lemma Gauge.components (h : Gauge X z f) (hs : System M X) (he : G u = field X z f) :
    Components X.a X.b u.re f.re (f*z).re ∧ Components X.a X.b u.im f.im (f*z).im := by
  have hf := h.basic hs
  have hz := hf.mul (h.root_basic hs)
  refine ⟨⟨?_,hf.re,hz.re⟩,⟨?_,hf.im,hz.im⟩⟩
  · funext i
    have hh := congrArg QuadraticAlgebra.re (congrFun he i)
    rw [field,nv,smul_add,smul_smul] at hh
    simpa only [ga,gb,G_emb,G_re,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      QuadraticAlgebra.re_add,real_mul,emb_re,emb_im,mul_zero,sub_zero] using hh
  funext i
  have hh := congrArg QuadraticAlgebra.im (congrFun he i)
  rw [field,nv,smul_add,smul_smul] at hh
  simpa only [ga,gb,G_emb,G_im,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    QuadraticAlgebra.im_add,imag_mul,emb_re,emb_im,mul_zero,zero_add] using hh

def jac (z f : Q p) := QuadraticAlgebra.norm f * z.im

lemma Gauge.jac_unit (h : Gauge X z f) (hs : System M X) : IsUnit (jac z f) := by
  have hh : IsUnit z.im := Recovery.unit (h.nonreal hs)
  exact (h.unit.map QuadraticAlgebra.norm).mul hh

lemma Gauge.direction (h : Gauge X z f) (hs : System M X) (he : G u = field X z f) :
    Singular.direction u.re u.im = jac z f • X.field := by
  obtain ⟨ha,hb⟩ := h.components hs he
  rw [ha.pair hb]
  have hh : f.re*(f*z).im-(f*z).re*f.im = jac z f := by
    rw [jac,Elliptic.norm,real_mul,imag_mul]
    ring
  rw [hh]
  rfl

end Heat.Helmholtz.Elliptic
