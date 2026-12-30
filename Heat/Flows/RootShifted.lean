module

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

def shiftedPair (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) (p q s : ℝ) : Prop :=
  if p+q = 0 then
    ∃ M N W, HeatOn (Opposite.r p '' B) I radius 4 W ∧
      ∀ t ∈ I, ∀ z ∈ B, u t z = W t (Opposite.r p z) + M*Opposite.h p z +
        N*(Opposite.h p z^2-Opposite.r p z^2/2-8*p^2*Opposite.r p z)
  else ∃! v : Coeff 6, Snapshot.Agrees B I u
    ((Q.pencil6 p q).temperature (Q.x p) (Q.y q) s v)

/-- Exhaustive global Q profiles, with the stationary harmonic
correction written explicitly in the opposite-shift case. -/
theorem shifted_iff (hp : p ≠ 0) (hq : q ≠ 0)
    (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hr : ∀ z ∈ B, regular (Q.x p) (Q.y q) z)
    (he : Pencil.Fits B (Q.x p) (Q.y q) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) :
    solves B E I u ↔ shiftedPair B I u p q s := by
  unfold shiftedPair
  split_ifs with h
  · have hq' : q = -p := by linarith
    subst q
    exact Opposite.classification hp ho hc hn hr he hi ⟨⟨s,hs⟩,hj⟩
  exact (Q.six ho ⟨hn,hc.isPreconnected⟩ hr hp hq h he hi hj hs).2 u

end Root
end Split
end Heat.Flows
