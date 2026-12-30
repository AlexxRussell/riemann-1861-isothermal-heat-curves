module

public import Heat.Helmholtz.EllipticReady

@[expose] public section

/-! The characteristic equations and the phase values are shared by the finite record. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

open Singular (det)
variable {p : Point} {H K : Model p} {ζ : ℂ} {r s : germs p} {M : Recovery.Law}

open Roots (axisA axisB formA formB coeff)
open Singular (pivot same_gradient same_hessian)
open Recovery (stamp_spatial stamp_label Coeff)

lemma same_row {U W : Rows p} (he : Coeff (Line.vanish p 0) 4 (W-U)) (i j : ℕ) (h : i+j ≤ 4) :
    coeff W i j = coeff U i j := by
  have hh := he i j h
  rw [Pi.sub_apply,Pi.sub_apply,Line.zero_jet,map_sub,sub_eq_zero] at hh
  exact hh

lemma same_seed (he : K.stamp = H.stamp) (ζ : ℂ) :
    (Roots.Root K ζ ↔ Roots.Root H ζ) ∧
    Roots.off K ζ = Roots.off H ζ ∧ Roots.drift K ζ = Roots.drift H ζ ∧
    Roots.diag K ζ = Roots.diag H ζ ∧ Roots.test K ζ = Roots.test H ζ := by
  have hs := stamp_spatial he
  have hu := same_row (stamp_label he).slope
  have hv := same_row (stamp_label he).cross
  have hp : pivot K = pivot H := hv 0 0 (by decide)
  simp only [Roots.Root,Roots.test,Roots.radius,Roots.off,Roots.diag,Roots.drift,
    Roots.normal,Roots.opp,Roots.area,Roots.left,Roots.right,axisA,axisB,formA,formB,hp,
    same_gradient hs.first,same_gradient hs.last,same_hessian hs.first,same_hessian hs.last,
    hu 0 0 (by decide),hu 0 1 (by decide),hu 1 0 (by decide),
    hv 0 1 (by decide),hv 1 0 (by decide),iff_self,and_self]

variable {x y : Q p}

lemma same_phase (hx : Resonant H x) (hy : Resonant K y)
    (hs : Recovery.System M H) (ht : Recovery.System M K)
    (he : K.stamp = H.stamp) (hz : ev p y = ev p x) :
    ev p (phase K y) = ev p (phase H x) := by
  have hf := congrArg (ev p) hx.phase_eq
  have hg := congrArg (ev p) hy.phase_eq
  rw [map_mul,ev_off hx.toBranch hs,map_neg,ev_diag hx.toBranch hs] at hf
  rw [map_mul,ev_off hy.toBranch ht,map_neg,ev_diag hy.toBranch ht,hz,
    (same_seed he _).2.1,(same_seed he _).2.2.2.1] at hg
  exact mul_left_cancel₀ (hx.off_ne hs) (hg.trans hf.symm)

end Heat.Helmholtz.Elliptic
