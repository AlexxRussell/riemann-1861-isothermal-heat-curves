module

public import Heat.Flows.ObliqueAvoid

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

namespace Placement

def off (R : Placement) (x : Point) := R.lat x ≠ 0 ∨ R.z x ≠ 0
def size (R : Placement) (x : Point) := √(R.lat x ^ 2 + R.rise x ^ 2)
def sine (R : Placement) (x : Point) := R.lat x / R.size x
def cosine (R : Placement) (x : Point) := R.rise x / R.size x

lemma positive (hr : 0 < r x) (hn : R.off x) : 0 < R.lat x ^ 2 + R.rise x ^ 2 := by
  rcases hn with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hr.ne' h))

lemma size_pos (hr : 0 < r x) (hn : R.off x) : 0 < R.size x :=
  Real.sqrt_pos.mpr (positive hr hn)

lemma size_analytic (hr : 0 < r x) (hn : R.off x) : AnalyticAt ℝ R.size x := by
  have ha : AnalyticAt ℝ (fun y => R.lat y ^ 2 + R.rise y ^ 2) x :=
    ((R.lat_analytic _).pow 2).add ((R.rise_analytic hr).pow 2)
  exact (ha.contDiffAt.sqrt (positive hr hn).ne').analyticAt

lemma sine_analytic (hr : 0 < r x) (hn : R.off x) : AnalyticAt ℝ R.sine x :=
  (R.lat_analytic _).div (size_analytic hr hn) (size_pos hr hn).ne'

lemma cosine_analytic (hr : 0 < r x) (hn : R.off x) : AnalyticAt ℝ R.cosine x :=
  (R.rise_analytic hr).div (size_analytic hr hn) (size_pos hr hn).ne'

lemma unit_pair (hr : 0 < r x) (hn : R.off x) : R.sine x ^ 2 + R.cosine x ^ 2 = 1 := by
  rw [sine,cosine,div_pow,div_pow,← add_div,size,Real.sq_sqrt (positive hr hn).le,
    div_self (positive hr hn).ne']

end Placement

end Oblique
end Circular
end Transnormal
end Heat.Flows
