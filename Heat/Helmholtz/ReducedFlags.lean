module

public import Heat.Helmholtz.ReducedRead

@[expose] public section

/-! The polynomial flags on the normalized chart are exactly the zero, constant and dependent cases in the original coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}
variable {A B C : Scalar} {μ ν σ : ℝ} {k : ChartType} {b : Kind} {l : Fin 4}
  {P : Recovery.Cover k A B C μ ν σ o}

def Occurs (k : ChartType) (A B C : Scalar) (o : Point) : Kind → Prop
  | .zero => ∀ᶠ x in 𝓝 o, C x = 0
  | .fixed => ∃ z, ∀ᶠ x in 𝓝 o, C x = z
  | .left => ∀ᶠ x in 𝓝 o, tangent (k.left A B) C x = 0
  | .right => ∀ᶠ x in 𝓝 o, tangent (k.right A B) C x = 0

lemma dependent_iff (k : ChartType) :
    Occurs k A B C o (dependent k) ↔ ∀ᶠ x in 𝓝 o, tangent A C x = 0 := by
  cases k <;> rfl

lemma flag_iff (P : Recovery.Cover k A B C μ ν σ o) (b : Kind) :
    Flag (record P).entries b ↔ Occurs k A B C o b := by
  let T : Index → germs o := (record P).entries
  change Flag T b ↔ _
  let h := P.ordinary.submersion
  have hc : AnalyticAt ℝ C o := (P.analytic.comp h.pair_ana).congr P.formula.symm
  have he : modeAt T 0 = Null.atPoint hc :=
    (Recovery.table_at h P.analytic).trans ((Null.eq_iff _ hc).mpr P.formula.symm)
  have hh : Line.grad (Null.atPoint hc) =
      modeAt T 1 • Line.grad (Null.atPoint h.aa) +
      modeAt T 2 • Line.grad (Null.atPoint h.ab) := by
    rw [←he]
    exact funext (Recovery.table_tracks h P.analytic 0 0)
  have hr := P.system.frame.regular
  have hf : modeAt T 1 = 0 ∧ modeAt T 2 = 0 ↔
      ∃ z, ∀ᶠ x in 𝓝 o, C x = z := (fixed_iff hr hh).symm.trans (constant_iff hc)
  cases b with
  | fixed => exact hf
  | zero =>
    change modeAt T 0 = 0 ∧ _ ↔ _
    rw [he,Null.zero_iff,hf]
    exact ⟨And.left,fun hz => ⟨hz,0,hz⟩⟩
  | left => exact (cross_left hr hh).symm.trans (tangent_iff h.aa hc)
  | right => exact (cross_right hr hh).symm.trans (tangent_iff h.ab hc)

end Reduced

end Heat.Helmholtz.Rational
