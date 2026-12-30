module

public import Heat.Flows.SplitColumns

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}


def unitDiffusion (_ : ℝ) : ℝ := 1
def radius (r : ℝ) := 4*r

lemma straight : col unitDiffusion 0 = fun _ => ![1,0,0] := by
  funext z
  simp only [col,unitDiffusion,zero_mul]

theorem plane_one (hk : k ≠ 0) (hk' : k ≠ 1) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular P.axis (P.aniso k) z)
    (he : Six.Pencil.Fits B P.axis (P.aniso k) E) (hi : IsOpen I) :
    solves B E I u ↔ Columns B I u P.axis (P.aniso k) unitDiffusion 0 0 (2*(1+k)) := by
  have hm := P.model_one k
  rw [←straight] at hm
  simpa only [mul_zero,add_zero] using
    columns (u := u) hm (mul_zero _) ho hc hr
      (fun _ hz => (P.ranks_one ho hz hk hk' (hr _ hz)).2) he hi

theorem plane_two (hd : d ≠ 0) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular P.axis (P.parab d) z)
    (he : Six.Pencil.Fits B P.axis (P.parab d) E) (hi : IsOpen I) :
    solves B E I u ↔ Columns B I u P.axis (P.parab d) unitDiffusion 0 0 2 := by
  have hm := P.model_two d
  rw [←straight] at hm
  simpa only [mul_zero,add_zero] using
    columns (u := u) hm (mul_zero _) ho hc hr
      (fun _ hz => (P.ranks_two ho hz hd (hr _ hz)).2) he hi

theorem jordan (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular J.r (J.h d) z)
    (he : Six.Pencil.Fits B J.r (J.h d) E) (hi : IsOpen I) :
    solves B E I u ↔ Columns B I u J.r (J.h d) radius 4 8 0 := by
  have hm : Model J.r (J.h d) 4 0 last (col radius 2) := J.model d
  rw [columns hm (zero_mul _) ho hc hr (fun _ hz => (J.ranks ho hz (hr _ hz)).2) he hi]
  norm_num

end Split
end Heat.Flows
