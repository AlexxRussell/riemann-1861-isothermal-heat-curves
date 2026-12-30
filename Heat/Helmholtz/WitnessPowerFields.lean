module

public import Heat.Helmholtz.WitnessPowerPeak

@[expose] public section

/-! The two polynomial families each have four free real coefficients. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

structure Coeff where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ

lemma along_line {d : Data} (ha : ∀ p, AnalyticAt ℝ f p)
    (hd : ∀ p, HasDerivAt (fun t : ℝ => f (p + t • d.W p)) (g p) 0) :
    Along d.W f g :=
  ⟨ha,fun p => (D_line (d.W p) (ha p)).unique (hd p)⟩

end Power

end Heat.Helmholtz.Witness
