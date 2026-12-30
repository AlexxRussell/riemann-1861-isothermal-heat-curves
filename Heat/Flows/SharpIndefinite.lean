module

public import Heat.Flows.SharpDefinite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


def patch := ball ![2,1,1] (1/4)

lemma inside (hx : x ∈ patch) : 7/4 < x 0 ∧ 3/4 < x 1 ∧ 3/4 < x 2 := by
  have h := hx.2
  simp at h
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (x 0-2),sq_nonneg (x 1-1),sq_nonneg (x 2-1)]

lemma connected : IsConnected patch :=
  ⟨⟨![2,1,1],mem_ball (by norm_num)⟩,(convex_physical_ball _ _).isPreconnected⟩

theorem indefinite : det (direction (-2) 1 1) = -48 ∧ SixExample (-2) patch ∧
    ∀ t x, field (-2) t x =
      X (-2) 1 x ^ 2 + X (-2) 1 x*Y 1 x + Y 1 x +
      t*(-28*X (-2) 1 x-6*Y 1 x)+84*t^2 := by
  refine ⟨by norm_num [fibre_type],?_,fun t x => by unfold field;ring⟩
  refine example_of_ne (open_ball _ _) connected (by norm_num) (by norm_num [D.pencil6_regular]) ?_
  intro x hx
  obtain ⟨hu,hv,hw⟩ := inside hx
  refine ⟨regular_xy (by norm_num) (by linarith) (by linarith),?_⟩
  have h : jac (-2) 1 1 (-(1+(-2))) 1 x =
      -32*x 0^2-6*x 1^2-10*x 2^2 + 28 := by
    unfold jac X Y D.y U V
    ring
  rw [h]
  nlinarith [sq_nonneg (x 0-7/4),sq_nonneg (x 1),sq_nonneg (x 2)]

end Sharp
end Heat.Flows
