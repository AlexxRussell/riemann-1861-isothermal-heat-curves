module

public import Heat.Helmholtz.EllipticSymbol

@[expose] public section

/-! Reality rules out the last isotropic cubic when the second tensor annihilates the asymptotic tangent. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ten3 Vec3 part horiz trans size)
open Recovery (Cube Harmonic Kernel Model Law System)
open Roots (vec mat ten poly)

variable {R S : Cube} {K : Ten3 ℂ} {A B N L : Vec3 ℂ} {t z : ℂ}

lemma separate (R S : Cube) (z : ℂ) (A : Vec3 ℂ) :
    part (poly R S z) A A = part (ten R) A A + z • part (ten S) A A := by
  funext i
  simp only [part,poly,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Singular.bil_sum,
    add_mul,mul_add,Finset.sum_add_distrib,mul_assoc,mul_left_comm z,Finset.mul_sum]

lemma conjugate (R : Cube) (A : Vec3 ℂ) :
    part (ten R) (star A) (star A) = star (part (ten R) A A) := by
  funext i
  simp only [part,Singular.bil_sum,Pi.star_apply,ten,mat,vec,star_sum,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma reality (h : Pure (poly R S z) L) (hl : L ⬝ᵥ L = 0)
    (hn : L ≠ 0) (hz : z.im ≠ 0) (hs : part (ten S) L L = 0) :
    R = 0 ∧ S = 0 := by
  have hr := h.vanish hl
  rw [separate,hs,smul_zero,add_zero] at hr
  apply Roots.poly_nonreal hz
  apply h.zero hn
  rw [separate,conjugate,conjugate,hr,hs,star_zero,smul_zero,add_zero]

end Heat.Helmholtz.Elliptic
