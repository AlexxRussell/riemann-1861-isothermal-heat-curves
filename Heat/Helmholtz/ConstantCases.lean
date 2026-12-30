module

public import Heat.Helmholtz.ConstantOrientation

@[expose] public section

/-! The normal direction fixes a unique case for each pair. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Fiber.Envelope (shear)
open MixedWave (Stationary)
variable {B : Set Point} {a b c : Scalar} {μ ν σ d r s : ℝ}

inductive Case where
  | general
  | direct (r : ℝ)
  | reverse

def Case.Applies (B : Set Point) (a b : Scalar) : Case → Prop
  | .general => ¬ WideWave.Fixed B a b
  | .direct r => Stationary B (shear a b r) b
  | .reverse => Stationary B (shear b a 0) a

theorem unique_case (ho : IsOpen B) (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (hr : pairRank B a b = 3) : ∃! k, Case.Applies B a b k := by
  by_cases hf : WideWave.Fixed B a b
  · rcases hf with ⟨r,h⟩|h
    · refine ⟨.direct r,h,?_⟩
      rintro (_|s|_) hk
      · exact (hk (.inl ⟨r,h⟩)).elim
      · exact congrArg Case.direct (single ho ha hb hr hk h)
      exact (exclusive ho ha hb hr h hk).elim
    refine ⟨.reverse,h,?_⟩
    rintro (_|s|_) hk
    · exact (hk (.inr h)).elim
    · exact (exclusive ho ha hb hr hk h).elim
    rfl
  refine ⟨.general,hf,?_⟩
  rintro (_|s|_) hk
  · rfl
  · exact (hf (.inl ⟨s,hk⟩)).elim
  exact (hf (.inr hk)).elim

end ConstantMode

end Heat.Helmholtz.Rational
