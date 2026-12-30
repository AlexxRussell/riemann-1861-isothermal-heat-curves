module

public import Heat.Helmholtz.RealizeBasic

@[expose] public section

/-! Construct the normalized line on the actual two-dimensional label space. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

def intercept (X : Fin 4 → Labels → ℝ) := liftVec (X 0) (X 1) 0
def direction (X : Fin 4 → Labels → ℝ) := liftVec (X 2) (X 3) 1

lemma Represents.normalized (h : Represents φ H t) (hm : Mark t y) (hr : Regular y)
    (hs : Submersion A B o) (ha : Null.atPoint hs.aa = base t false) (hb : Null.atPoint hs.ab = base t true)
    {X : Fin 4 → Labels → ℝ} (hX : ∀ i, AnalyticAt ℝ (X i) (Flows.pair A B o))
    (he : ∀ i, Null.atPoint ((hX i).comp hs.pair_ana) = row t i) :
    NormalizedLine A B o (intercept X) (direction X) := by
  refine ⟨hs,lift_analytic (hX 0) (hX 1) _,lift_analytic (hX 2) (hX 3) _,?_,
    (rate_submersion h.spatial hm hr hs.aa hs.ab ha hb).2,
    Eventually.of_forall fun _ => ⟨rfl,rfl⟩,?_⟩
  · have hx (i) : X i (Flows.pair A B o) = row y i :=
      (congrArg (evaluate o) (he i)).trans (hm _)
    change 0 < X 0 (Flows.pair A B o)^2 - 4*X 0 (Flows.pair A B o)*X 1 (Flows.pair A B o)*X 3 (Flows.pair A B o)
      + 4*X 1 (Flows.pair A B o)^2*X 2 (Flows.pair A B o)
    simp only [hx]
    exact hr.2
  have h₁ := h.square
  have h₂ := h.mixed
  simp only [←ha,←hb,←he,Umbilic.speed,Line.grad_at,Line.dot_pack,Subtype.ext_iff] at h₁ h₂
  have u : ∀ᶠ x in 𝓝 o, Flows.gram A B x 0 = X 0 (Flows.pair A B x)+parameter A B x*X 2 (Flows.pair A B x) :=
    Germ.coe_eq.mp h₁
  have v : ∀ᶠ x in 𝓝 o, Flows.gram A B x 1 = X 1 (Flows.pair A B x)+parameter A B x*X 3 (Flows.pair A B x) :=
    Germ.coe_eq.mp h₂
  filter_upwards [u,v] with x hx hy
  funext i
  fin_cases i
  · exact hx
  · exact hy
  exact (by simp : parameter A B x = 0+parameter A B x*1)

end Realize

end Heat.Helmholtz.Rational
