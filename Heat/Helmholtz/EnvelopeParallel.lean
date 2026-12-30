module

public import Heat.Helmholtz.EnvelopeRecover

@[expose] public section

/-! Each constant ruling is exactly the parallel envelope of profiles. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}


open Bivariate

def Parallel (c : ℝ) (F : Labels → ℝ) (p : Labels) : Prop :=
  ∃ (d : ℝ) (g : ℝ → ℝ), AnalyticAt ℝ g (straight c p) ∧
    ∀ᶠ q in 𝓝 p, F q = d*q 1 + g (straight c q)

lemma Ruled.of_constant_gradient {f : germs p} {c d : ℝ}
    (he : Y f = scalar p d + scalar p c * X f) :
    Ruled (scalar p c) f := by
  constructor
  · have hh := congrArg X he
    simpa using hh
  have hh := congrArg Y he
  simpa [yx] using hh

theorem parallel_iff (hf : AnalyticAt ℝ F p) (c : ℝ) :
    Ruled (scalar p c) (Bivariate.atPoint hf) ↔ Parallel c F p := by
  refine ⟨parallel hf,?_⟩
  rintro ⟨d,g,hg,he⟩
  have ht := straight_parameter p c
  have h₀ : Y (Bivariate.atPoint ht.ana) = scalar p c * X (Bivariate.atPoint ht.ana) := by
    change Y (Line (scalar p c)) = scalar p c * X (Line (scalar p c))
    simp [Line]
  have hh : Bivariate.atPoint hf =
      scalar p d * label p 1 + substitution ht.ana hg :=
    Subtype.ext (Germ.coe_eq.mpr he)
  apply Ruled.of_constant_gradient (d:=d)
  rw [hh]
  simp only [diff_add,diff_mul,diff_scalar,X_right,Y_right,chain]
  linear_combination substitution ht.ana hg.deriv * h₀

end Envelope

end Heat.Helmholtz.Fiber
