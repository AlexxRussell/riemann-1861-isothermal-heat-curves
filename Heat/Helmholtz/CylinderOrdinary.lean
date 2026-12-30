module

public import Heat.Helmholtz.CylinderRegion

@[expose] public section

/-! On a dense open locus all three functions are forced by the scalar label and the profile. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


namespace Spec

def Ordinary (s : Spec) (G : ℝ → ℝ) (t : ℝ) :=
  deriv (deriv G) t ≠ 0 ∧ s.Q G t ≠ 0

def A (s : Spec) (G : ℝ → ℝ) (t : ℝ) := s.rhs G t / deriv (deriv G) t
def B (s : Spec) (G : ℝ → ℝ) (t : ℝ) := s.Q G t / deriv (deriv G) t
def mode (s : Spec) (G : ℝ → ℝ) (r : Scalar) : Scalar :=
  fun y => (speedSq r y - s.A G (r y)) / s.B G (r y)
def left (s : Spec) (G : ℝ → ℝ) (r : Scalar) := shear r (s.mode G r) (-s.k)
def right (s : Spec) (G : ℝ → ℝ) (r : Scalar) := shear (G ∘ r) (s.mode G r) s.d

variable {s : Spec} {G : ℝ → ℝ} {t : ℝ} {x : Point} {r b : Scalar}

lemma B_ne (h : s.Ordinary G t) : s.B G t ≠ 0 := div_ne_zero h.2 h.1

lemma analyticQ (h : AnalyticAt ℝ G t) (s : Spec) : AnalyticAt ℝ (s.Q G) t :=
  analyticAt_const.sub (analyticAt_const.mul h.deriv)

lemma near (h : s.Ordinary G t) (hg : AnalyticAt ℝ G t) :
    ∀ᶠ y in 𝓝 t, s.Ordinary G y :=
  (hg.deriv.deriv.continuousAt.eventually_ne h.1).and ((analyticQ hg s).continuousAt.eventually_ne h.2)

lemma analyticA (h : s.Ordinary G t) (hg : AnalyticAt ℝ G t) : AnalyticAt ℝ (s.A G) t := by
  have ha : AnalyticAt ℝ (s.rhs G) t :=
    (analyticAt_const.mul hg).sub ((analyticAt_const.mul analyticAt_id).mul hg.deriv)
  exact ha.div hg.deriv.deriv h.1

lemma analyticB (h : s.Ordinary G t) (hg : AnalyticAt ℝ G t) : AnalyticAt ℝ (s.B G) t :=
  (analyticQ hg s).div hg.deriv.deriv h.1

lemma solves (h : s.Ordinary G (r x)) :
    s.Energy r b G x ↔ speedSq r x = s.A G (r x) + s.B G (r x) * b x := by
  rw [Spec.Energy,A,B,div_mul_eq_mul_div,← add_div,eq_div_iff h.1,mul_comm (speedSq r x)]

lemma forced (h : s.Ordinary G (r x)) :
    s.Energy r b G x ↔ b x = s.mode G r x := by
  rw [solves h,mode,eq_div_iff (B_ne h)]
  constructor <;> intro he <;> linear_combination -he

end Spec

namespace Region

variable {s : Spec} {B U : Set Point} {a b c : Scalar} {G : ℝ → ℝ} {x : Point}
  (h : Region s B U a b c G)

include h

lemma ordinary (hx : x ∈ U) : ∃ᶠ y in 𝓝 x, s.Ordinary G (shear a b s.k y) := by
  intro he
  obtain ⟨y,hn,hy,hz⟩ := ((h.curved hx).and_eventually ((h.patch.eventually_mem hx).and
    (eventually_eventually_nhds.mpr he))).exists
  have hg := (h.hg hy).deriv.deriv.comp (h.hr hy)
  obtain ⟨z,hq,hz,hn⟩ := ((h.forcing hy).and_eventually
    (hz.and (hg.continuousAt.eventually_ne hn))).exists
  exact hz ⟨hn,hq⟩

theorem dense : Generic U (fun x => s.Ordinary G (shear a b s.k x)) := by
  let V := {x | x ∈ U ∧ s.Ordinary G (shear a b s.k x)}
  have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun y hy =>
    (h.patch.eventually_mem hy.1).and
      ((h.hr hy.1).continuousAt.eventually (Spec.near hy.2 (h.hg hy.1)))
  refine ⟨V,hv,fun _ hy => hy.1,?_,fun _ hy => hy.2⟩
  intro x hx
  rw [mem_closure_iff_frequently]
  exact ((h.ordinary hx).and_eventually (h.patch.eventually_mem hx)).mono fun _ h => ⟨h.2,h.1⟩

end Region

end Heat.Helmholtz.Cylinder
