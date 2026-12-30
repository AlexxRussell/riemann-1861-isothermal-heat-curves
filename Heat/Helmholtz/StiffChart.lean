module

public import Heat.Helmholtz.StiffExtract

@[expose] public section

/-! The reconstructed analytic profile realizes the stored derivatives and the scalar normal form. -/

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


open ScalarJet (analytic_profile profile)

lemma initial_profile (h : Cylinder.Region S U U a b' c G) (ho : o ∈ U) :
    Null.atPoint (shear_ana (h.hc ho) (h.hb ho) (-S.d)) =
      Null.atPoint ((h.hg ho).comp (h.hr ho)) := by
  apply (Null.eq_iff _ _).mpr
  filter_upwards [h.identity ho] with x hx
  rw [Fiber.Envelope.shear,hx,Fiber.Envelope.shear,Function.comp_apply]
  ring

lemma profile_chart (h : Cylinder.Region (spec y) U U a b' c G) (ho : o ∈ U)
    (he : ∀ j : Fin 7, T (height j) =
      Null.atPoint ((analytic_profile (h.hg ho) j.val).comp (h.hr ho)))
    (hm : ∀ i, evaluate o (T i) = y i) (hg : evaluate o (guard o T) ≠ 0) :
    ScalarJet.Chart (spec y) a b' c (Fiber.Envelope.shear a b' (spec y).k) G o := by
  obtain ⟨_,h₁,h₂⟩ := guard_read hm hg
  have ha (j : Fin 7) :
      ScalarJet.profile j.val G (Fiber.Envelope.shear a b' (spec y).k o) = y (height j) := by
    rw [←hm,he,Line.evaluate_at]
    rfl
  rw [←ha 2] at h₁
  rw [←ha 1] at h₂
  have hd : Cylinder.Data (spec y) (Fiber.Envelope.shear a b' (spec y).k) G o :=
    ⟨h.hr ho,h.hg ho,h₁,h₂⟩
  filter_upwards [h.patch.eventually_mem ho,hd.near] with x hx hx'
  obtain ⟨hl,hr,he,hw⟩ := h.laws hx hx'.ordinary
  have hs : ∀ᶠ z in 𝓝 x, (spec y).Drift (Fiber.Envelope.shear a b' (spec y).k) G z := by
    filter_upwards [h.patch.eventually_mem hx,hl.near] with z hz hz'
    exact (h.laws hz hz'.ordinary).2.2.1
  exact ⟨⟨hl,hr,he,(hl.balance_iff hs).mpr hw⟩,h.recovers hx hx'.ordinary⟩

end Stiff

end Heat.Helmholtz.Rational
