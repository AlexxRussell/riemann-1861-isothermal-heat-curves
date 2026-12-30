module

public import Heat.Flows.HolProfile

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}


lemma deriv_eq {k : ℂ → ℂ} (ho : IsOpen U)
    (hj : AnalyticOnNhd ℂ j (coords '' U)) (hk : AnalyticOnNhd ℂ k (coords '' U))
    (he : EqOn (realPart j) (realPart k) U) : EqOn (deriv j) (deriv k) (coords '' U) := by
  rintro _ ⟨z,hz,rfl⟩
  have hw := mem_image_of_mem coords hz
  have hv : fderiv ℝ (realPart j) z = fderiv ℝ (realPart k) z := (he.eventuallyEq_of_mem (ho.mem_nhds hz)).fderiv_eq
  rw [← grad_hol (hj _ hw).differentiableAt,← grad_hol (hk _ hw).differentiableAt,
    grad_eval,grad_eval]
  unfold step
  rw [hv]

theorem unique {K : ℝ → ℂ → ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hz : z ∈ U)
    (hg : ComplexHeat (coords '' U) I c u G) (hk : ComplexHeat (coords '' U) I c u K)
    (he : ∀ t ∈ I, EqOn (realPart (G t)) (realPart (K t)) U)
    (h₀ : imagPart (G s) z = imagPart (K s) z) :
    ∀ t ∈ I, EqOn (G t) (K t) (coords '' U) := by
  have hw := mem_image_of_mem coords hz
  have hb := coords.isOpenMap U ho
  have hd (t) (ht : t ∈ I) := deriv_eq ho (hg.hol _ ht) (hk.hol _ ht) (he t ht)
  have ht₀ : EqOn (fun t => G t (coords z)) (fun t => K t (coords z)) I := by
    apply hi.eqOn_of_deriv_eq hj
      (fun _ ht => (hg.time _ ht _ hw).differentiableAt.differentiableWithinAt)
      (fun _ ht => (hk.time _ ht _ hw).differentiableAt.differentiableWithinAt)
      _ hs (Complex.ext (he _ hs hz) h₀)
    intro t ht
    have hd₂ := ((hd t ht).eventuallyEq_of_mem (hb.mem_nhds hw)).deriv_eq
    rw [(hg.time _ ht _ hw).deriv,(hk.time _ ht _ hw).deriv,L,L,hd₂,hd _ ht hw]
  intro t ht
  exact hb.eqOn_of_deriv_eq (hc.image coords coords.continuous.continuousOn)
    (hg.hol _ ht).differentiableOn (hk.hol _ ht).differentiableOn (hd t ht) hw (ht₀ ht)

end Hol
end Heat.Flows
