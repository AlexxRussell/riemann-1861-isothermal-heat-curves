module

public import Heat.Helmholtz.RootsLead

@[expose] public section

/-! Nonzero shear or its persistent vanishing resolves both cubics, outside the conjugate exceptional branch. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

open Singular (Lead pairA pairB Step Stable)
open Umbilic (Vec)
open Recovery (strand level)

variable {V : Vec p} {n : ℕ} {i : Fin 3} {f g u v : germs p} {r s : ℝ}

lemma recover_mixed (hz : Root X z) (hn : z ≠ opp X z)
    (hb : (↑(evaluate p (leanA X)) : ℂ) + z * ↑(evaluate p (leanB X)) = 0)
    (hk : evaluate p (leanB X) ≠ 0)
    (he : (evaluate p (leanA X) - pivot X * evaluate p (leanB X)) * r +
      (coeff X.U 0 0 * evaluate p (leanB X) - pivot X * evaluate p (leanA X)) * s = 0) :
    ↑r + z*↑s = 0 := by
  have hh := congrArg Complex.ofReal he
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_zero] at hh
  have hs : z+↑(pivot X) ≠ 0 := by
    intro he
    apply hn
    unfold opp
    linear_combination 2*he
  apply mul_left_cancel₀ (mul_ne_zero hs (Complex.ofReal_ne_zero.mpr hk))
  unfold Root at hz
  linear_combination -hh + (↑r - ↑(pivot X)*↑s)*hb +
    ↑(evaluate p (leanB X))*↑s*hz

lemma resolved (h : Step M X Y V n) (he : Y.stamp = X.stamp)
    (hn : coeff X.U 0 0 ≠ pivot X ^ 2) (hx : Stable (tilt X)) (hy : Stable (tilt Y)) :
    Resolved X (pairA X Y V n) (pairB X Y V n) := by
  intro z hz hb
  have hk := hz.tilt h.left hn hb
  have ht : evaluate p (tilt X) = 0 := by
    apply Complex.ofReal_injective
    rw [hz.tilt_eq,hk,zero_mul,Complex.ofReal_zero]
  have hx' := hx.resolve_right (not_not.mpr ht)
  have hy' := hy.resolve_right (not_not.mpr ((tilt_same he).trans ht))
  apply mixed_zero (harmonic h.kernel.first h.kernel.last z) (hz.radical h.kernel)
    (regular h.left) (hz.radius_ne h.left)
  rw [vec_cross,poly_part]
  funext i
  exact recover_mixed hz (hz.distinct hn) hk (rate_ne h.left) (lead_tilt h he i hx' hy')

theorem lift (he : Y.stamp = X.stamp)
    (hn : coeff X.U 0 0 ≠ pivot X ^ 2) (hx : Stable (tilt X)) (hy : Stable (tilt Y))
    (hr : ¬ Resonance X) : Singular.Lift M X Y := by
  intro V n h
  obtain ⟨ha,hb⟩ := detect h.left h.kernel (resolved h he hn hx hy) hr hn
  exact h.finish (by rw [ha,hb,smul_zero,sub_zero]) hb

end Heat.Helmholtz.Roots
