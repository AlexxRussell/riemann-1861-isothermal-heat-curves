module

public import Heat.Helmholtz.CubicGeometry

@[expose] public section

/-! The image of the cubic graph on any open submersion domain
is contained in no nonzero quadric, including degenerate quadrics. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {B : Set Point} {a b : Scalar} {p : Point}

lemma identity (ho : IsOpen B) (hp : p ∈ B) (ha : ContDiffAt ℝ 2 a p)
    (hb : ContDiffAt ℝ 2 b p) (hr : regular a b p) {F : ℝ → ℝ → ℝ}
    (hF : ∀ x : Labels, AnalyticAt ℝ (fun q : Labels => F (q 0) (q 1)) x)
    (hz : ∀ x ∈ B, F (a x) (b x) = 0) : ∀ u v, F u v = 0 := by
  obtain ⟨σ,hσ,hc,hi,_⟩ := arc_section ho hp ha hb hr
  have hv : ∀ᶠ q in 𝓝 (pair a b p), σ q ∈ B := hc.continuousAt (ho.mem_nhds (by rwa [hσ]))
  have hloc : (fun q : Labels => F (q 0) (q 1)) =ᶠ[𝓝 (pair a b p)] 0 := by
    filter_upwards [hi,hv] with q he hq
    dsimp
    rw [← he]
    exact hz _ hq
  have h : AnalyticOnNhd ℝ (fun q : Labels => F (q 0) (q 1)) univ := fun x _ => hF x
  intro u v
  exact h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_univ : Convex ℝ (univ : Set Labels)).isPreconnected
    (mem_univ _) hloc (mem_univ ![u,v])

def quadratic (d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ x y z : ℝ) :=
  d₀ + d₁*x + d₂*y + d₃*z + d₄*x^2 + d₅*x*y + d₆*x*z + d₇*y^2 + d₈*y*z + d₉*z^2

def NoQuadric (B : Set Point) (a b c : Scalar) : Prop :=
  ∀ d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ : ℝ,
    (∀ x ∈ B, quadratic d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ (a x) (b x) (c x) = 0) →
      d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 0 ∧
      d₅ = 0 ∧ d₆ = 0 ∧ d₇ = 0 ∧ d₈ = 0 ∧ d₉ = 0

theorem excludes_quadric (ho : IsOpen B) (hp : p ∈ B) (ha : ContDiffAt ℝ 2 a p)
    (hb : ContDiffAt ℝ 2 b p) (hr : regular a b p) :
    NoQuadric B a b (fun x => relation (a x) (b x)) := by
  intro d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ hz
  let F := fun u v => quadratic d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ u v (relation u v)
  have h := identity ho hp ha hb hr (F:=F)
    (by intro x; unfold F quadratic relation; apply ContDiffAt.analyticAt; fun_prop) hz
  have h₀ := h 0 0
  have h₁ := h 0 1
  have h₂ := h 0 (-1)
  have h₃ := h 1 0
  have h₄ := h 1 1
  have h₅ := h 1 (-1)
  have h₆ := h (-1) 0
  have h₇ := h (-1) 1
  have h₈ := h (-1) (-1)
  have h₉ := h 2 0
  clear h hz
  norm_num [F,quadratic,relation] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  refine ⟨h₀,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

end Heat.Helmholtz.Hol.Cube
