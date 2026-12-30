module

public import Heat.Helmholtz.RealizeRelabel

@[expose] public section

/-! Distinct eigenvalues yield an actual rank-two Helmholtz triple on a neighbourhood in the original orientation. -/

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

variable {X : ℕ → ℕ → Batch p} {Y : Recovery.Rows o}

variable {σ : ℝ} {P : Recovery.Patch M A B C σ o}

open Umbilic (walk transport)
open Singular (gramVec alongGram secondGram)
variable {μ ν : ℝ} {W : Recovery.Model o}

lemma original_lap (P : Recovery.Cover k A B C μ ν σ o) :
    ∀ᶠ x in 𝓝 o, laplacian A x = μ*A x ∧ laplacian B x = ν*B x := by
  have hf := P.ordinary.drift_eq
  cases k
  · simp only [Recovery.ChartType.law,Recovery.ChartType.left,Recovery.ChartType.right,
      Recovery.diag_flow] at hf
    exact hf.mono fun _ hx => ⟨congrFun hx 0,congrFun hx 1⟩
  · simp only [Recovery.ChartType.law,Recovery.ChartType.left,Recovery.ChartType.right,
      Recovery.diag_flow] at hf
    exact hf.mono fun _ hx => ⟨congrFun hx 1,congrFun hx 0⟩
  simp only [Recovery.ChartType.law,Recovery.ChartType.left,Recovery.ChartType.right,
    Recovery.shear_flow] at hf
  filter_upwards [hf,(original P).toSubmersion.near] with x hx hs
  have h₁ : laplacian A x = μ*A x := congrFun hx 0
  have h₂ : laplacian (A+B) x = μ*A x + ν*((A+B) x-A x) := congrFun hx 1
  have h₃ := hs.mix_l 1 1
  rw [Fiber.mix_sum] at h₃
  refine ⟨h₁,?_⟩
  rw [Pi.add_apply,add_sub_cancel_left] at h₂
  linear_combination h₂ - h₁ - h₃

theorem ball (P : Recovery.Cover k A B C μ ν σ o) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ) :
    ∃ ε > 0, Triple (Metric.ball o ε) A B C μ ν σ ∧ pairRank (Metric.ball o ε) A B = 2 := by
  have h := original P
  have h₁ : ∀ᶠ x in 𝓝 o, AnalyticAt ℝ A x ∧ laplacian A x = μ*A x :=
    h.aa.eventually_analyticAt.and ((original_lap P).mono fun _ hx => hx.1)
  have h₂ : ∀ᶠ x in 𝓝 o, AnalyticAt ℝ B x ∧ laplacian B x = ν*B x :=
    h.ab.eventually_analyticAt.and ((original_lap P).mono fun _ hx => hx.2)
  have hr : ∀ᶠ x in 𝓝 o, planeRank A B C x := by
    filter_upwards [h.toSubmersion.near,h.flat] with x hx he
    exact Taylor.plane_iff.mpr ⟨he,Taylor.positive_iff.mpr (.inl hx.reg)⟩
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (hr.and (h.line.and (h₁.and (h₂.and h.third))))
  exact ⟨ε,hε,⟨hd,Singular.eigen_on (fun _ h => (hh h).2.2.1),
    Singular.eigen_on (fun _ h => (hh h).2.2.2.1),Singular.eigen_on (fun _ h => (hh h).2.2.2.2),
    fun _ h => (hh h).1⟩,Singular.pair_on (Metric.mem_ball_self hε)
      h.varying (fun _ h => (hh h).2.1)⟩

end Realize

end Heat.Helmholtz.Rational
