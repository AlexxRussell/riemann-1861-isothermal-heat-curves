module

public import Heat.Flows.SplitCylinders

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

variable {h l : Scalar} {m n p q j : ℝ}


variable {sq : Bool}

theorem shift_one (hk : k ≠ 0) (hk' : k ≠ 1) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular (P.first sq) (P.second (P.aniso k) m n j) z)
    (he : Six.Pencil.Fits B (P.first sq) (P.second (P.aniso k) m n j) E) (hi : IsOpen I) :
    solves B E I u ↔ Columns B I u P.axis (P.aniso k) unitDiffusion 0 0 (2*(1+k)) := by
  obtain ⟨ha,hb⟩ := shifted hc (P.aniso_data k).smooth hr he
  exact plane_one hk hk' ho hc ha hb hi

theorem shift_two (hd : d ≠ 0) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular (P.first sq) (P.second (P.parab d) m n j) z)
    (he : Six.Pencil.Fits B (P.first sq) (P.second (P.parab d) m n j) E) (hi : IsOpen I) :
    solves B E I u ↔ Columns B I u P.axis (P.parab d) unitDiffusion 0 0 2 := by
  obtain ⟨ha,hb⟩ := shifted hc (P.parab_data d).smooth hr he
  exact plane_two hd ho hc ha hb hi

theorem shift_three {r : ℝ} (hk : 0 < k) (hl : 0 < p) (hkp : k^2+p^2 = 1)
    (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular (P.first sq) (P.second (P.tilted k p d) m n j) z)
    (he : Six.Pencil.Fits B (P.first sq) (P.second (P.tilted k p d) m n j) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hx : r ∈ P.axis '' B) :
    solves B E I u ↔ Sums B I u P.axis (P.tilted k p d) unitDiffusion radius 0 4 s r := by
  obtain ⟨ha,hb⟩ := shifted hc (P.tilted_data k p d hkp).smooth hr he
  exact plane_three hk hl hkp ho hc ha hb hi hj hs hx

end Split
end Heat.Flows
