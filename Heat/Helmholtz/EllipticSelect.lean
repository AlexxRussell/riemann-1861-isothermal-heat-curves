module

public import Heat.Helmholtz.EllipticStamp

@[expose] public section

/-! At ordinary seeds only the vanishing-defect branch remains outside finite determination. -/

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

def ExactField (H : Model p) := ∃ z, Resonant H z ∧ defect H z = 0

lemma select (h : Ready H) (hs : Recovery.System M H) (hz : Roots.Root H ζ)
    (hb : Roots.off H ζ ≠ 0) (hc : Roots.drift H ζ = 0) (ht : Roots.test H ζ = 0) :
    ∃ z, Resonant H z ∧ ev p z = ζ ∧ Stable (torsion H z) := by
  obtain ⟨z,hz',rfl,hq,hc',hk⟩ := h ζ hz (Roots.nonreal hs hb ht)
  rw [drift] at hc
  rw [← ev_off hz' hs] at hb
  rw [← ev_test hz' hs] at ht
  have ha : -(↑(Roots.area H) : ℂ)^2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Roots.area_ne hs)))
  exact ⟨z,⟨hz',unit hb,hc'.resolve_right (not_not.mpr ((mul_eq_zero.mp hc).resolve_left ha)),
    hq.resolve_right (not_not.mpr ht)⟩,rfl,hk⟩

theorem raises (h : Ready H) (h' : Ready K) (hs : Recovery.System M H)
    (hs' : Recovery.System M K) (he : K.stamp = H.stamp)
    (hr : Roots.Resonance H) (hn : ¬ ExactField H) : Recovery.Raises H K := by
  obtain ⟨ζ,hz,hb,hc,ht⟩ := hr
  obtain ⟨z,hx,rfl,hk⟩ := select h hs hz hb hc ht
  obtain ⟨hz',hb',hc',_,ht'⟩ := same_seed he (ev p z)
  obtain ⟨w,hy,hw,_⟩ := select h' hs' (hz'.mpr hz) (hb'.trans_ne hb) (hc'.trans hc)
    (ht'.trans ht)
  have hne : ev p (defect H z) ≠ 0 := by
    intro hh
    apply hn
    refine ⟨z,hx,?_⟩
    have hq := congrArg (ev p) (hx.defect_eq hs)
    rw [map_mul,hh,mul_zero] at hq
    apply (hx.denom_unit hs).mul_left_cancel
    rw [hx.defect_eq hs,hk.resolve_right (not_not.mpr hq.symm),mul_zero]
  intro Z n ho hp hl
  exact Singular.Lift.raises (lift hx hy hw (same_phase hx hy hs hs' he hw) hne) hs hs' ho hp hl

end Heat.Helmholtz.Elliptic
