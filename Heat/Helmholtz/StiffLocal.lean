module

public import Heat.Helmholtz.StiffChart

@[expose] public section

/-! Each admissible state reconstructs a genuine rank-three fixed-direction chart on a ball. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}

open Realize (Send Transfer)
variable {φ : Transfer s o} {T : Slot → germs o} {y : Slot → ℝ}

open Null (atPoint)
open Fiber.Envelope (shear_ana)
open Metric (ball)
variable {a b' c l : Scalar} {S : Cylinder.Spec} {G : ℝ → ℝ} {U : Set Point} {ε : ℝ}


def Local : Ray.Result Slot := fun o y T =>
  ∃ a b c : Scalar, ∃ G : ℝ → ℝ,
  ∃ ha : AnalyticAt ℝ a o, ∃ hb : AnalyticAt ℝ b o, ∃ hc : AnalyticAt ℝ c o,
  ∃ chart : ScalarJet.Chart (spec y) a b c (Fiber.Envelope.shear a b (spec y).k) G o,
    Ray.Ordinary a b c o ∧ modes T = ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc] ∧
    T root = Null.atPoint (shear_ana ha hb (spec y).k) ∧
    (∀ i, T (spatial i) = atCart (T root) i.1.val i.2.1.val i.2.2.val) ∧
    (∀ j : Fin 7, T (height j) = chart.solution.sequence j.val) ∧
    ∃ ε > 0, Triple (Metric.ball o ε) a b c (spec y).μ (spec y).ν (spec y).σ ∧
      RankCase (Metric.ball o ε) a b c 3

lemma Represents.realize (h : Represents φ D z T) (hm : ∀ i, evaluate o (T i) = y i)
    (hg : evaluate o (guard o T) ≠ 0) : Local o y T := by
  obtain ⟨a,b,c,ha,hb,hc,hd,ho,ε,hε,ht,hr⟩ :=
    h.modes.local_modes (entries hm) (guard_read hm hg).1
  have he := modes_of hd
  obtain ⟨hl,_,hx⟩ := h.extract hm ha hb hc he
  have he' : ∀ᶠ x in 𝓝 o, tangent (Fiber.Envelope.shear a b (spec y).k)
      (Fiber.Envelope.shear c b (-(spec y).d)) x = 0 := by
    apply tangent_zero (F:=T (height 1)) (shear_ana ha hb _) (shear_ana hc hb _)
    intro i
    rw [←hx,←hl]
    exact h.step 0 (by decide) i
  obtain ⟨U,G,hu,hU⟩ := local_region (S:=spec y) ha hb hε ht ho he'
  have h₀ := hx.trans (initial_profile hU hu)
  have h₁ := profile_heights h (hU.hr hu) (Cylinder.shear_nonzero ha hb ho.1 _)
    (hU.hg hu) hl h₀
  have h₂ := profile_chart hU hu h₁ hm hg
  exact ⟨a,b,c,G,ha,hb,hc,h₂,ho,he,hl,h.cartesian,h₁,ε,hε,ht,hr⟩

theorem checked (hd : Admissible D z) (hg : Good (readAt p) (Ray.gateAt D.source)) :
    Ray.Checked (state D z) guard Local :=
  Ray.checked (closed hd) (guard_carries D z) (guard_good hg)
    (fun h hm ht => (show Represents _ D z _ from h).realize hm ht)

end Stiff

end Heat.Helmholtz.Rational
