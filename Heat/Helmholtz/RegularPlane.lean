module

public import Heat.Helmholtz.FiveModes

@[expose] public section

/-! The rank-three Gram plane descends analytically, including
the affine intercept, on each nonzero-coordinate patch of its normal. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def unitEntry (G : Field3) (i : Fin 3) (x : Point) : Point := fun j => ratio G i j x

def planeAxis (a b : Scalar) (i : Fin 3) := unitEntry (wedge a b) i

def planeHeight (a b : Scalar) (i : Fin 3) := fun y => planeAxis a b i y ⬝ᵥ gram a b y

structure RegularPlane (a b : Scalar) (i : Fin 3) (x : Point) : Prop extends Submersion a b x where
  pivot : wedge a b x i ≠ 0
  plane : ∀ᶠ y in 𝓝 x, volume a b y = 0

structure NormalizedPlane (a b : Scalar) (i : Fin 3) (x : Point)
    (N : Labels → Point) (A : Labels → ℝ) : Prop extends RegularPlane a b i x where
  direction : AnalyticAt ℝ N (pair a b x)
  height : AnalyticAt ℝ A (pair a b x)
  axis_eq : planeAxis a b i =ᶠ[𝓝 x] N ∘ pair a b
  height_eq : planeHeight a b i =ᶠ[𝓝 x] A ∘ pair a b

variable {a b : Scalar} {i : Fin 3} {x : Point} {N : Labels → Point} {A : Labels → ℝ}

lemma unit_eq (G : Field3) (i : Fin 3) (x : Point) :
    unitEntry G i x = (G x i)⁻¹ • G x := funext fun _ => div_eq_inv_mul _ _

namespace RegularPlane

lemma near (h : RegularPlane a b i x) : ∀ᶠ y in 𝓝 x, RegularPlane a b i y := by
  filter_upwards [h.toSubmersion.near,
    (anaCoord (anaWedge h.aa h.ab) i).continuousAt.eventually_ne h.pivot,
    eventually_eventually_nhds.mpr h.plane] with y a b c
  exact ⟨a,b,c⟩

lemma nonzero (h : RegularPlane a b i x) : wedge a b x ≠ 0 :=
  fun he => h.pivot (by rw [he]; rfl)

lemma entry (h : RegularPlane a b i x) (j : Fin 3) :
    Basic (tangent a b) x (fun y => planeAxis a b i y j) := by
  have ha := anaWedge h.aa h.ab
  refine ⟨anaDiv (anaCoord ha _) (anaCoord ha _) h.pivot,?_⟩
  filter_upwards [h.near] with y hy
  exact fixed_ratio a b (anaWedge hy.aa hy.ab)
    (wedge_parallel hy.aa hy.ab hy.plane.self_of_nhds) hy.pivot j

lemma axis_analytic (h : RegularPlane a b i x) : AnalyticAt ℝ (planeAxis a b i) x :=
  (contDiffAt_pi.mpr (fun j => (h.entry j).ana.contDiffAt (n:=ω))).analyticAt

lemma height_basic (h : RegularPlane a b i x) :
    Basic (tangent a b) x (planeHeight a b i) := by
  refine ⟨anaDot h.axis_analytic h.aG,?_⟩
  filter_upwards [h.near] with y hy
  have hd : D (tangent a b y) (planeAxis a b i) y = 0 := by
    funext j
    rw [← D_coord _ hy.axis_analytic]
    exact (hy.entry j).zero
  change D (tangent a b y) (fun z => planeAxis a b i z ⬝ᵥ gram a b z) y = 0
  rw [D_dot _ hy.axis_analytic hy.aG,hd,zero_dotProduct,zero_add]
  change planeAxis a b i y ⬝ᵥ first a b y = 0
  rw [planeAxis,unit_eq,smul_dotProduct,dotProduct_comm,wedge,dot_self_cross,smul_zero]

theorem normal (h : RegularPlane a b i x) : ∃ N A, NormalizedPlane a b i x N A := by
  obtain ⟨N,hn,he⟩ := h.factor3 (A:=planeAxis a b i) h.entry
  obtain ⟨A,ha,hf⟩ := h.factor h.height_basic
  exact ⟨N,A,h,hn,ha,he,hf⟩

end RegularPlane

namespace NormalizedPlane

lemma near (h : NormalizedPlane a b i x N A) : ∀ᶠ y in 𝓝 x, NormalizedPlane a b i y N A := by
  filter_upwards [h.toRegularPlane.near,h.toSubmersion.pair_cont.eventually
    h.direction.eventually_analyticAt,h.toSubmersion.pair_cont.eventually
    h.height.eventually_analyticAt,eventually_eventually_nhds.mpr h.axis_eq,
    eventually_eventually_nhds.mpr h.height_eq] with y a b c d e
  exact ⟨a,b,c,d,e⟩

lemma slot (h : NormalizedPlane a b i x N A) : N (pair a b x) i = 1 :=
  (congrFun h.axis_eq.eq_of_nhds.symm i).trans (div_self h.pivot)

lemma equation (h : NormalizedPlane a b i x N A) :
    N (pair a b x) ⬝ᵥ gram a b x = A (pair a b x) := by
  have he : planeAxis a b i x = N (pair a b x) := h.axis_eq.eq_of_nhds
  rw [← he]
  exact h.height_eq.eq_of_nhds

lemma direction_eq (h : NormalizedPlane a b i x N A) :
    N (pair a b x) = (wedge a b x i)⁻¹ • wedge a b x :=
  h.axis_eq.eq_of_nhds.symm.trans (unit_eq _ _ _)

end NormalizedPlane

end Heat.Helmholtz.Fiber
