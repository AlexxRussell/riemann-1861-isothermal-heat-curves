module

public import Heat.Helmholtz.EikonalLine

@[expose] public section

/-! A regular unit-potential representation gives a genuine analytic triple of pair rank two and definite Gram direction. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Recovery (Cover ChartType)
open Umbilic (walk)
open Singular (alongGram secondGram seed)
variable {p : Point} {μ ν σ : ℝ} {a b c : Scalar} {B : Set Point} {k : ChartType}
  {u : Q p} {d : ℂ → ℂ}

def Profiles (u : Q p) (X : Fin 3 → germs p) (μ ν σ : ℝ) :=
  Regular u ∧ ∃ d, Drift u d ∧ ∀ i, Represents u d (![μ,ν,σ] i) (X i)

lemma line_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (h : 0 < gramDet (seed (alongGram (Null.atPoint ha) (Null.atPoint hb))) ∧
      alongGram (Null.atPoint ha) (Null.atPoint hb) ⨯₃
        secondGram (Null.atPoint ha) (Null.atPoint hb) = 0) :
    0 < gramDet (Helmholtz.first a b p) ∧ ∀ᶠ y in 𝓝 p, wedge a b y = 0 := by
  obtain ⟨h₁,h₂⟩ := h
  rw [Singular.along_at] at h₁
  rw [Singular.along_at,Singular.second_at,Line.cross_pack] at h₂
  have hh (j : Fin 3) := (Null.zero_iff (anaCoord (anaWedge ha hb) j)).mp (congrFun h₂ j)
  exact ⟨h₁,(eventually_all.mpr hh).mono fun _ hy => funext hy⟩

theorem converse (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hc : AnalyticAt ℝ c p)
    (hr : Flows.regular a b p) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    (hf : Profiles u ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc] μ ν σ) :
    0 < gramDet (Helmholtz.first a b p) ∧
    ∃ ε > 0, Triple (Metric.ball p ε) a b c μ ν σ ∧ pairRank (Metric.ball p ε) a b = 2 := by
  obtain ⟨h,d,h₀,he⟩ := hf
  have h₁ := (he 0).basic
  have h₂ := (he 1).basic
  have h₃ := (he 2).basic
  have ht := Singular.rank_at ha hb hc hr (h.rank h₁ h₂ h₃)
  obtain ⟨hf,hw⟩ := line_at ha hb (h.line h₁ h₂ ((Singular.separate_iff ha hb).mpr hr))
  have ha' := Singular.eigen_at ha ((he 0).eigen h h₀)
  have hb' := Singular.eigen_at hb ((he 1).eigen h h₀)
  have hc' := Singular.eigen_at hc ((he 2).eigen h h₀)
  have hn : Helmholtz.first a b p ≠ 0 := by
    intro hz
    simp [gramDet,hz] at hf
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (ht.and (hw.and (ha'.and (hb'.and hc'))))
  exact ⟨hf,ε,hε,⟨hd,Singular.eigen_on (fun _ h => (hh h).2.2.1),
    Singular.eigen_on (fun _ h => (hh h).2.2.2.1),Singular.eigen_on (fun _ h => (hh h).2.2.2.2),
    fun _ h => (hh h).1⟩,Singular.pair_on (Metric.mem_ball_self hε) hn (fun _ h => (hh h).2.1)⟩

end Heat.Helmholtz.Elliptic
