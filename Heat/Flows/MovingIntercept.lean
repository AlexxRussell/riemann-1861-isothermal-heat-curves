module

public import Heat.Flows.MovingSecant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

def intercept (r s : Scalar) (V : Labels → Labels) (i : Fin 2) (x : Point) :=
  drift r s x i - slope r s V i x * speed s x

lemma value (hx : x ∈ B) (i : Fin 2) :
    intercept r s V i x = W (pair r s x) i-A (pair r s x) 2*V (pair r s x) i := by
  rw [intercept,(line h hx).2]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,slope]
  ring

lemma from_labels (hx : x ∈ B) (hf : AnalyticAt ℝ f x)
    (he : ∀ u ∈ B, ∀ v ∈ B, pair r s u = pair r s v → f u = f v) :
    Fiber.Basic (Heat.Helmholtz.tangent r s) x f := by
  refine ⟨hf,?_⟩
  filter_upwards [h.dom.mem_nhds hx,hf.eventually_analyticAt] with z hz hz'
  exact Z_of_arc_constant h.dom hz (h.first _ hz) (h.second _ hz) hz'
    (fun _ hy => he _ (on_arc hy).1 _ hz (pair_eq_iff.mpr (on_arc hy).2))

lemma slope_basic (hx : x ∈ B) (i : Fin 2) : Fiber.Basic (Heat.Helmholtz.tangent r s) x (slope r s V i) := by
  apply from_labels h hx (slope_analytic h hx i)
  intro u _ v _ he
  rw [slope,slope,he]

lemma intercept_basic (hx : x ∈ B) (i : Fin 2) :
    Fiber.Basic (Heat.Helmholtz.tangent r s) x (intercept r s V i) := by
  have hd := Snapshot.drift_analytic (h.first _ hx) (h.second _ hx)
  have hi : AnalyticAt ℝ (intercept r s V i) x :=
    (analyticAt_pi_iff.mp hd i).sub ((slope_analytic h hx i).mul (speed_analytic (h.second _ hx)))
  apply from_labels h hx hi
  intro u hu v hv he
  rw [value h hu,value h hv,he]

lemma first_basic (hx : x ∈ B) : Fiber.Basic (Heat.Helmholtz.tangent r s) x (speed r) := by
  apply from_labels h hx (speed_analytic (h.first _ hx))
  intro u hu v hv he
  change gram r s u 0 = gram r s v 0
  rw [(line h hu).1,(line h hv).1,he]
  simp [Split.last]

end Vertical
end Spatial

end Moving
end Heat.Flows
