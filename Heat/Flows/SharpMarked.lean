module

public import Heat.Flows.SharpProportional

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


theorem one_fibre (ho : IsOpen B) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : Six.Pencil.Fits B (X a b) (Y c) E)
    (hx : x ∈ B) (hr : regular (X a b) (Y c) x) :
    (∀ y ∈ B, E x y → ∃ r : ℝ, gram (X a b) (Y c) y = r • gram (X a b) (Y c) x) ↔
      X a b x = 0 ∧ Y c x = 0 := by
  let W := {y | y ∈ B ∧ E x y}
  have hsub (y) (hy : y ∈ W) : X a b y = X a b x ∧ Y c y = Y c x :=
    pair_eq_iff.mp (he.upper x hx _ hy.1 hy.2).symm
  have hv : ∃ y ∈ W, gram (X a b) (Y c) y ≠ gram (X a b) (Y c) x := by
    by_contra! hn
    have h (y) (hy : y ∈ connectedComponentIn (fibre (X a b) (Y c) B x) x) := hn y
      ⟨(connectedComponentIn_subset _ _ hy).1,he.lower x hx y (connectedComponentIn_subset _ _ hy).1 hy⟩
    have h₁ : arcRank (X a b) (Y c) B x = 1 :=
      rankOn_one (fun y hy z hz => (h _ hy).trans (h _ hz).symm)
    rw [(ranks ho ha hb hc hx hr).1] at h₁
    norm_num at h₁
  rw [← proportional ha hb hc hr hsub hv]
  exact ⟨fun h y hy => h y hy.1 hy.2,fun h y hy he' => h y ⟨hy,he'⟩⟩

lemma local_ball {P : Point → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball x r, P z := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,hr,fun y hy => hb ?_⟩
  have hd : (y 0-x 0)^2+(y 1-x 1)^2+(y 2-x 2)^2 < r^2 := hy.2
  rw [Metric.mem_ball,dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq,abs_lt]
  fin_cases i <;> norm_num <;> constructor <;>
    nlinarith [sq_nonneg (y 0-x 0),sq_nonneg (y 1-x 1),sq_nonneg (y 2-x 2)]

def mark (a : ℝ) : Point := ![(√a)⁻¹,1,1]

lemma at_mark (ha : 1 ≤ a) :
    X a 1 (mark a) = 0 ∧ Y 1 (mark a) = 0 ∧
      regular (X a 1) (Y 1) (mark a) ∧ jac a 1 1 (-(1+a)) 1 (mark a) ≠ 0 := by
  have h : 0 < a := by linarith
  have hx : X a 1 (mark a) = 0 := by
    simp [X,mark,inv_pow,sq_sqrt h.le,h.ne']
  have hy : Y 1 (mark a) = 0 := by simp [Y,D.y,mark]
  refine ⟨hx,hy,regular_xy h.ne' ?_ ?_,?_⟩
  · simp [mark,(Real.sqrt_pos.2 h).ne']
  · simp [mark]
  rw [jac,hx,hy,U]
  linarith

end Sharp
end Heat.Flows
