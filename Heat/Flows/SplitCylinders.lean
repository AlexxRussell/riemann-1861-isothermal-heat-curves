module

public import Heat.Flows.SplitSums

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


theorem plane_three {r : ℝ} (hk : 0 < k) (hl : 0 < p) (hkp : k^2+p^2 = 1)
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ z ∈ B, regular P.axis (P.tilted k p d) z)
    (he : Six.Pencil.Fits B P.axis (P.tilted k p d) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hx : r ∈ P.axis '' B) :
    solves B E I u ↔ Sums B I u P.axis (P.tilted k p d) unitDiffusion radius 0 4 s r :=
  sums (a := unitDiffusion) (b := radius) (P.model_three hkp d) ho hc hr
    (fun _ hz => (P.ranks_three ho hz hk hl hkp (hr _ hz)).2) he hi hj hs hx

theorem real_c {r : ℝ} (hm : m^2+n^2=1) (hp : p^2+q^2=1) (hne : m*q-n*p ≠ 0)
    (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular (RealC.x m n c) (RealC.x p q d) z)
    (he : Six.Pencil.Fits B (RealC.x m n c) (RealC.x p q d) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hx : r ∈ RealC.x m n c '' B) :
    solves B E I u ↔ Sums B I u (RealC.x m n c) (RealC.x p q d) radius radius 4 4 s r :=
  sums (a := radius) (b := radius) (RealC.model hm hp c d) ho hc hr
    (fun _ hz => (RealC.ranks ho hz hm hp hne (hr _ hz)).2) he hi hj hs hx

end Split
end Heat.Flows
