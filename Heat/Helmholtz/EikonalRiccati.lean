module

public import Heat.Helmholtz.EikonalSpan

@[expose] public section

/-! The variable Gram coordinate removes the transverse derivative of the divergence. -/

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

lemma Gauge.parallel (h : Gauge X z f) (hs : System M X) (hg : Basic X g)
    (hd : Basic X (along (field X z f) g)) :
    G g = along (field X z f) g • field X z f := by
  obtain ⟨u,v,hu,hv,he⟩ := hg.decompose hs
  let t := v-u*z
  have ht : Basic X t := hv.sub (hu.mul (h.root_basic hs))
  have h₁ : G g = u • nv X z + t • gb X := by
    rw [he,nv,smul_add,smul_smul,add_assoc,← add_smul,show u*z+t=v by unfold t; ring]
  have h₂ : along (field X z f) g =
      f*(u*rad X z+t*row X.D 0 0) + f*t*(z+row X.V 0 0)*time X := by
    rw [along,field,smul_dotProduct,smul_eq_mul,h₁,dotProduct_add,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,h.width hs,nv_gb hs]
    ring
  have hf := h.basic hs
  have ha := hf.mul ((hu.mul (h.rad_basic hs)).add (ht.mul (Basic.row hs.trackD 0 0)))
  have hb := (hf.mul ht).mul ((h.root_basic hs).add (Basic.row hs.trackV 0 0))
  have h₃ := hd.rates ha hb h₂ hs
  have hu' : IsUnit (z+row X.V 0 0) := isUnit_of_mul_isUnit_right h.simple
  have ht' : t = 0 := h.unit.mul_left_cancel (hu'.mul_right_cancel (by
    rw [h₃,mul_zero,zero_mul]))
  rw [ht',zero_smul,add_zero] at h₁
  rw [along,h₁,field,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,h.width hs,
    smul_smul]
  rw [show u*(f*rad X z)*f = u by linear_combination u*h.normed]

theorem Gauge.riccati (h : Gauge X z f) (hs : System M X) :
    (2 : Q p) • G (divg (field X z f)) = (-divg (field X z f)^2) • field X z f := by
  have hg := h.basic_div hs
  have he := h.bochner hs
  have hh := eq_neg_of_add_eq_zero_left he
  have hd := Basic.half (X:=X) (f:=along (field X z f) (divg (field X z f)))
    (by rw [hh,sq]; exact (hg.mul hg).neg)
  rw [h.parallel hs hg hd,smul_smul,hh]

end Heat.Helmholtz.Elliptic
