module

public import Heat.Helmholtz.EllipticReality

@[expose] public section

/-! The extra characteristic equation with nonzero coefficient resolves the entire third symbol. -/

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

open Recovery (Kernel Cube)
open Singular (part)
open Roots (axisA axisB poly ten)

variable {R S : Cube}

lemma Resonant.off_ne (h : Resonant X z) (hs : System M X) : Roots.off X (ev p z) ≠ 0 := by
  rw [← ev_off h.toBranch hs]
  exact (h.shear.map (ev p)).ne_zero

lemma Resonant.nonreal (h : Resonant X z) (hs : System M X) : (ev p z).im ≠ 0 := by
  apply Roots.nonreal hs (h.off_ne hs)
  rw [← ev_test h.toBranch hs,h.vanish,map_zero]

lemma Resonant.eigen (h : Resonant X z) (hs : System M X) (hk : Kernel X R S) :
    part (poly R S (ev p z)) (vec (axisB X))
      (Singular.trans (Roots.normal X (ev p z)) (vec (axisB X))) =
    ev p (phase X z) • part (poly R S (ev p z)) (vec (axisB X)) (vec (axisB X)) := by
  have hf := congrArg (ev p) h.phase_eq
  rw [map_mul,ev_off h.toBranch hs,map_neg,ev_diag h.toBranch hs] at hf
  have hh := h.point.row hk hs
  unfold Roots.Coupled at hh
  rw [drift,h.flat,map_zero,mul_zero,zero_smul] at hh
  rw [Roots.normal,Roots.arm_cross]
  funext i
  have ht := congrFun hh i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.zero_apply] at ht ⊢
  apply mul_left_cancel₀ (h.off_ne hs)
  linear_combination ht -
    part (poly R S (ev p z)) (vec (axisB X)) (vec (axisB X)) i * hf

lemma Resonant.pure (h : Resonant X z) (hs : System M X) (hk : Kernel X R S) :
    Pure (poly R S (ev p z)) (value (ray X z)) := by
  rw [ray,value_add,value_smul,value_pv h.toBranch hs,value_tv]
  apply Elliptic.pure (Roots.harmonic hk.first hk.last _) (h.point.radical hk) _ _ (h.eigen hs hk)
  · rw [Roots.normal,Roots.arm_size]
    exact Roots.regular hs
  rw [← map_pow,h.phase_sq,map_neg,ev_rad h.toBranch hs]
  rfl

theorem Resonant.force (h : Resonant X z) (hs : System M X) (hk : Kernel X R S)
    (he : part (ten S) (value (ray X z)) (value (ray X z)) = 0) : R = 0 ∧ S = 0 := by
  apply reality (h.pure hs hk) _ _ (h.nonreal hs) he
  · rw [← value_dot,h.null_eq hs,map_zero]
  intro hh
  have hu := ((h.isRay hs).transverse.map (ev p)).ne_zero
  rw [value_dot,hh,zero_dotProduct] at hu
  exact hu rfl

end Heat.Helmholtz.Elliptic
