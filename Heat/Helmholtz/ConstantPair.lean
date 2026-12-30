module

public import Heat.Helmholtz.BiWaveBudget

@[expose] public section

/-! Regular pairs with constant third mode and generic Gram rank three. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Null (germs)
open Line (evaluate)
open Realize (Send Transfer)
variable {Ω I : Type} {p : Ω → Point} {o : Point}
  {s : I → Batch p} {φ : Transfer s o}
  {f g : Batch p} {u v : germs o} {a b : Scalar} {μ ν σ c : ℝ}

def volume (u v : germs o) :=
  Ray.minor u v ⬝ᵥ Umbilic.transport (Singular.direction u v) (Singular.secondGram u v)

def Guard (u v : germs o) :=
  evaluate o (Ray.area u v) ≠ 0 ∧ evaluate o (Ray.minor u v ⬝ᵥ Ray.minor u v) ≠ 0

structure Pair (μ ν σ c : ℝ) (u v : germs o) : Prop where
  distinct : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ
  constant : σ * c = 0
  first : Line.Eigen μ u
  second : Line.Eigen ν v
  plane : volume u v = 0
  regular : Guard u v

lemma volume_at (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) :
    volume (Null.atPoint ha) (Null.atPoint hb) = Null.atPoint (anaVolume ha hb) := by
  rw [volume,Ray.minor,Singular.along_at,Singular.second_at,Singular.direction,
    Line.grad_at,Line.grad_at,Line.cross_pack,Line.cross_pack,Umbilic.transport_pack,
    Line.dot_pack]
  rfl

lemma guard_at (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) :
    Guard (Null.atPoint ha) (Null.atPoint hb) ↔ regular a b o ∧ wedge a b o ≠ 0 :=
  and_congr (Ray.area_at ha hb) (Ray.minor_at ha hb)

lemma constant_eigen (o : Point) (h : σ * c = 0) : Line.Eigen σ (Null.const o c) := by
  rw [Line.Eigen,←map_mul,h,map_zero]
  simp only [Line.lap,Null.diff_const,Line.diff_zero,add_zero]

end ConstantMode

end Heat.Helmholtz.Rational
