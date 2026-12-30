module

public import Heat.Flows.RootCommon
public import Heat.Flows.RootOpposite
public import Heat.Flows.SixQuadratic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}

variable {p q ℓ m : ℝ} {P : Correction} {l : Labels → ℝ}


open Six

def diagonal (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) (p q s : ℝ) (z : Point) : Prop :=
  if 1+p+q = 0 then Columns B I u (Sphere.r p) (Sphere.h p) radius 6 14 0
  else if p = -1 then branches B I u (One.r q) (One.h q) (One.K q) s z
  else if q = -1 then branches B I u (One.swapR p) (One.swapH p) (One.K p) s z
  else if p+q = 0 then branches B I u (One.sumR p) (One.sumH p) (One.K p⁻¹) s z
  else ∃! v : Coeff 6, Snapshot.Agrees B I u
    ((D.pencil6 p q).temperature (D.x p) (D.y q) s v)

/-- Exhaustive global D profiles in the given axes. The singular,
two-root and one-root cases need no excluded genericity hypotheses. -/
theorem diagonal_iff {z : Point} (hp : p ≠ 0) (hq : q ≠ 0)
    (ho : IsOpen B) (hc : Convex ℝ B) (hz : z ∈ B)
    (hr : ∀ z ∈ B, regular (D.x p) (D.y q) z)
    (he : Pencil.Fits B (D.x p) (D.y q) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) :
    solves B E I u ↔ diagonal B I u p q s z := by
  have hv (x) (hx : x ∈ B) := (D.ranks ho hx hp hq (hr _ hx)).2
  unfold diagonal
  split_ifs with hd hx hy hm
  · have hq' : q = -1-p := by linarith
    subst q
    exact Sphere.classification hp hq ho hc hr he hi
  · subst p
    obtain ⟨h₁,h₂,h₃⟩ := rebase (D.x_data (-1)) (D.y_data q) hr hv he 0 0
      (show (1:ℝ)*2-0*(q+1) ≠ 0 by norm_num)
    exact common (One.model q) ho hc hz h₁ h₂ h₃ hi hj hs
  · subst q
    obtain ⟨h₁,h₂,h₃⟩ := rebase (D.x_data p) (D.y_data (-1)) hr hv he 0 0
      (show (0:ℝ)*(p+1)-1*2 ≠ 0 by norm_num)
    exact common (One.swapped p) ho hc hz h₁ h₂ h₃ hi hj hs
  · have hq' : q = -p := by linarith
    subst q
    have hu : (1:ℝ)*(1+p⁻¹)-1*(1-p⁻¹) ≠ 0 := by
      rw [show (1:ℝ)*(1+p⁻¹)-1*(1-p⁻¹) = 2*p⁻¹ by ring]
      exact mul_ne_zero (by norm_num) (inv_ne_zero hp)
    obtain ⟨h₁,h₂,h₃⟩ := rebase (D.x_data p) (D.y_data (-p)) hr hv he 0 0 hu
    exact common (One.opposite hp) ho hc hz h₁ h₂ h₃ hi hj hs
  have h₁ : p+1 ≠ 0 := by intro h;apply hx;linarith
  have h₂ : q+1 ≠ 0 := by intro h;apply hy;linarith
  exact (D.six ho ⟨⟨z,hz⟩,hc.isPreconnected⟩ hr hp hq h₁ h₂ hm hd he hi hj hs).2 u

end Root
end Split
end Heat.Flows
