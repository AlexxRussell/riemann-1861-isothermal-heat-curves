module

public import Heat.Helmholtz.MixedWaveMatrices

@[expose] public section

/-! A symmetric cubic satisfying both contractions vanishes if it annihilates a good real line. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

abbrev Cubic := Axis → Axis → Point

structure CubicLaw (S : Axis → Point) (Q : Cubic) : Prop where
  front : ∀ i j k, Q i j k = Q j i k
  slice : ∀ i, MatrixLaw S (Q i)

variable {Q : Cubic}

lemma CubicLaw.zero (h : CubicLaw S Q) (hL : GoodLine S t)
    (hp : ∀ i, Plane (Q i) t) : ∀ i j k, Q i j k = 0 := by
  have h₁ := (h.slice 1).line (hp 1)
  have h₂ := (h.slice 2).line (hp 2)
  rw [h.front 2 1 1,(h.slice 1).symm 2 1,h.front 2 1 2,(h.slice 1).reduce (hp 1)] at h₂
  obtain ⟨hx,hy⟩ := pair_zero hL (show 0 < 1+t^2 by positivity) h₁
    (by linear_combination h₂)
  have he := (h.slice 1).zero (hp 1) hx hy
  intro i j k
  exact (h.slice i).zero (hp i) ((h.front _ _ _).trans (he _ _))
    ((h.front _ _ _).trans (he _ _)) j k

end MixedWave

end Heat.Helmholtz.Rational
