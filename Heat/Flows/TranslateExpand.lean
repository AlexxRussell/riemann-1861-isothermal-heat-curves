module

public import Heat.Flows.TranslateModel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {P : Model}

lemma expand (h : AnalyticAt ℝ l (p 0)) (g : AnalyticAt ℝ m (p 0))
    (A : Labels → Point) (W : Labels → Labels) :
    LineChart.reduce A W (fun q => l (q 0)+q 1*m (q 0)) p =
      reduceAt A W (p 0) (p 1) (deriv l (p 0)) (deriv (deriv l) (p 0))
        (m (p 0)) (deriv m (p 0)) (deriv (deriv m) (p 0)) := by
  have he : ![p 0,p 1] = p := by funext i;fin_cases i <;> rfl
  have hw' : ![W p 0,W p 1] = W p := by funext i;fin_cases i <;> rfl
  obtain ⟨h₁,h₂⟩ := affine_jet (z := p) h g
    (W p 0) (W p 1)
  rw [hw'] at h₂
  rw [LineChart.reduce,h₁,h₂,reduceAt,he]
  simp only [dot₃,cons_val]
  ring

abbrev Chart (P : Model) (B : Set Point) (a b : Scalar) :=
  LineChart B a b P.metric vertical P.drift 0

def sectionAt (a b : Scalar) (l m : ℝ → ℝ) (x : Point) := l (a x) + b x*m (a x)

lemma section_lap (h : Chart P B a b) (hx : x ∈ B) (hl : AnalyticAt ℝ l (a x))
    (hm : AnalyticAt ℝ m (a x)) :
    laplacian (sectionAt a b l m) x =
      reduceAt P.metric P.drift (a x) (b x) (deriv l (a x)) (deriv (deriv l) (a x))
        (m (a x)) (deriv m (a x)) (deriv (deriv m) (a x)) := by
  have he := lap (t := 0) (L := fun _ => l) (M := fun _ => m) h hx hl hm
  exact he.trans (expand (p := pair a b x) hl hm _ _)

lemma force (h : Chart P B a b) (hc : IsPreconnected B)
    (hl : AnalyticOnNhd ℝ l (a '' B)) (hm : AnalyticOnNhd ℝ m (a '' B))
    (hf : EqOn f (sectionAt a b l m) B) (hlap : EqOn (laplacian f) (sectionAt a b n z) B)
    (hs : s ∈ a '' B) :
    deriv (deriv l) s = 0 ∧ deriv (deriv m) s = P.slope * deriv m s := by
  obtain ⟨x,hx,rfl⟩ := hs
  let q := pair a b x
  have ho := (Transnormal.image h hc).1
  have hv : ∀ᶠ y in 𝓝 (q 1), Function.update q 1 y ∈ pair a b '' B :=
    (update_analytic q 1 (q 1)).continuousAt.eventually
      (ho.eventually_mem (by simpa using (mem_image_of_mem (pair a b) hx : q ∈ _)))
  apply P.force (a x) (q 1) (deriv l (a x)) _ (m (a x)) _ _ (n (a x)) (z (a x))
  filter_upwards [hv] with y hy
  obtain ⟨w,hw,hw'⟩ := hy
  have h₀ : a w = a x := by simpa [pair,q] using congrFun hw' 0
  have h₁ : b w = y := by simpa [pair] using congrFun hw' 1
  have h₂ := (hlap hw).symm.trans ((lap_congr (hf.eventuallyEq_of_mem
    (h.dom.mem_nhds hw))).trans (section_lap h hw (hl _ (mem_image_of_mem _ hw))
      (hm _ (mem_image_of_mem _ hw))))
  rw [sectionAt,h₀,h₁] at h₂
  exact h₂

end Translation
end Transnormal
end Heat.Flows
