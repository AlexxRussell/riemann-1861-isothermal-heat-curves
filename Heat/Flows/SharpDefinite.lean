module

public import Heat.Flows.SharpMarked

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


def field (a : ℝ) (t : ℝ) (x : Point) :=
  X a 1 x ^ 2 - (1+a)*X a 1 x*Y 1 x + Y 1 x +
  t*((12*a-4)*X a 1 x-2*(a^2-1)*Y 1 x)+(a-1)*(12*a-4)*t^2

theorem formula (a : ℝ) : field a = polynomial a 1 1 (-(1+a)) 1 := by
  funext t x
  unfold field polynomial heatPoly start quadraticForm speed U V last
  unfold U V
  ring

def rankSix (f g : Scalar) : Prop :=
  ∀ p : Point, ∃ M : Params →ₗ[ℝ] Fin 6 → ℝ, Module.finrank ℝ (LinearMap.range M) = 6 ∧
    ∀ d w, M (d,w) = sample (probe p (rows f g d w))

structure SixExample (a : ℝ) (B : Set Point) : Prop where
  reg : ∀ x ∈ B, regular (X a 1) (Y 1) x
  two : ∀ x ∈ B, TwoRanks (X a 1) (Y 1) B x
  killing : rankSix (X a 1) (Y 1)
  spans : Witness (X a 1) (Y 1) B (field a)
  dim : ∀ {E : Point → Point → Prop} {I : Set ℝ}, Six.Pencil.Fits B (X a 1) (Y 1) E →
    IsOpen I → IsConnected I → Dimension B I (solves B E I) 6
  prop : ∀ {E : Point → Point → Prop}, Six.Pencil.Fits B (X a 1) (Y 1) E →
    ∀ x ∈ B, (∀ y ∈ B, E x y → ∃ r : ℝ, gram (X a 1) (Y 1) y = r • gram (X a 1) (Y 1) x) ↔
      X a 1 x = 0 ∧ Y 1 x = 0

lemma example_of_ne (ho : IsOpen B) (hn : IsConnected B) (ha : a ≠ 0)
    (hp : (D.pencil6 (1/a) 1).regular)
    (hr : ∀ z ∈ B, regular (X a 1) (Y 1) z ∧ jac a 1 1 (-(1+a)) 1 z ≠ 0) :
    SixExample a B := by
  have h (z) (hz : z ∈ B) := (hr z hz).1
  refine ⟨h,fun _ hz => ranks ho ha one_ne_zero one_ne_zero hz (h _ hz),
    killing_rank ha one_ne_zero one_ne_zero,?_,?_,fun he _ hx =>
      one_fibre ho ha one_ne_zero one_ne_zero he hx (h _ hx)⟩
  · rw [formula]
    exact polynomial_witness (by ring) h (fun _ hz => (hr _ hz).2)
  intro E I he hi hj
  obtain ⟨t,ht⟩ := hj.nonempty
  exact (scaled_six ho hn ha h hp he hi hj.isPreconnected ht).1

/-- A regular marked proportional fibre inside an actual ball on which
the displayed polynomial spans throughout. -/
theorem definite (ha : 1 ≤ a) :
    det (direction a 1 1) = 16*(2*a+1) ∧ 0 < det (direction a 1 1) ∧
    X a 1 (mark a) = 0 ∧ Y 1 (mark a) = 0 ∧
    ∃ r : ℝ, 0 < r ∧ SixExample a (ball (mark a) r) := by
  have h : 0 < a := by linarith
  obtain ⟨hx,hy,_,hj⟩ := at_mark ha
  have hd : det (direction a 1 1) = 16*(2*a+1) := by rw [fibre_type];ring
  refine ⟨hd,by rw [hd];positivity,hx,hy,?_⟩
  have hm : ∀ᶠ x in 𝓝 (mark a), regular (X a 1) (Y 1) x ∧ jac a 1 1 (-(1+a)) 1 x ≠ 0 := by
    have hc : Continuous (jac a 1 1 (-(1+a)) 1) := by unfold jac X Y D.y; fun_prop
    have hc' (i : Fin 3) : Continuous (fun z : Point => z i) := continuous_apply _
    filter_upwards [hc.continuousAt.eventually_ne hj,
      (hc' 0).continuousAt.eventually_ne (show mark a 0 ≠ 0 by simp [mark,(sqrt_pos.2 h).ne']),
      (hc' 1).continuousAt.eventually_ne (show mark a 1 ≠ 0 by simp [mark])] with x hn h₀ h₁
    exact ⟨regular_xy h.ne' h₀ h₁,hn⟩
  obtain ⟨r,hr,hb⟩ := local_ball hm
  have hp : (D.pencil6 (1/a) 1).regular := by
    rw [D.pencil6_regular]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> positivity
  exact ⟨r,hr,example_of_ne (open_ball _ _) ⟨⟨_,mem_ball hr⟩,(convex_physical_ball _ _).isPreconnected⟩
    h.ne' hp hb⟩

end Sharp
end Heat.Flows
