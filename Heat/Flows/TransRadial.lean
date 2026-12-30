module

public import Heat.Flows.TransSpanning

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

variable {g μ η : ℝ → ℝ} {S : Set Labels}

def axis (_ : Labels) : Point := ![1,0,0]
def driftLaw (g μ η : ℝ → ℝ) (q : Labels) : Labels :=
  ![g (q 0),μ (q 0)*q 1 + η (q 0)]

def radial (g : ℝ → ℝ) (l : ℝ → ℝ) (s : ℝ) :=
  deriv (deriv l) s + g s * deriv l s

def evolution (J I : Set ℝ) (g μ η : ℝ → ℝ) (L M : ℝ → ℝ → ℝ) :=
  ∀ t ∈ I, ∀ s ∈ J,
    time L t s = radial g (L t) s + η s * M t s ∧
    time M t s = radial g (M t) s + μ s * M t s

lemma radial_eval (g μ η : ℝ → ℝ)
    (hl : AnalyticAt ℝ (L t) (p 0)) (hm : AnalyticAt ℝ (M t) (p 0)) :
    LineChart.reduce axis (driftLaw g μ η) (affine L M t) p =
      (radial g (L t) (p 0) + η (p 0) * M t (p 0)) +
        p 1 * (radial g (M t) (p 0) + μ (p 0) * M t (p 0)) := by
  obtain ⟨he,hf⟩ := affine_jet hl hm (g (p 0)) (μ (p 0)*p 1 + η (p 0))
  unfold LineChart.reduce Split.affine driftLaw
  rw [he,hf]
  simp only [axis,radial,dot₃,cons_val]
  ring

lemma law_iff (ho : IsOpen S) (hl : Good (proj 0 S) I L) (hm : Good (proj 0 S) I M) :
    LawOn S I axis (driftLaw g μ η) L M ↔ evolution (proj 0 S) I g μ η L M := by
  have he (t) (ht : t ∈ I) (q) (hq : q ∈ S) :=
    radial_eval g μ η (p := q) (hl.spatial _ ht _ (mem_proj 0 hq)) (hm.spatial _ ht _ (mem_proj 0 hq))
  constructor
  · intro hh r hr
    apply separate (w := time L r) (v := time M r)
      (p := fun s => radial g (L r) s + η s * M r s)
      (q := fun s => radial g (M r) s + μ s * M r s) ho
    exact fun y hy => (hh r hr y hy).trans (he r hr y hy)
  intro hh r hr y hy
  obtain ⟨h₁,h₂⟩ := hh r hr _ (mem_proj 0 hy)
  rw [he r hr y hy,h₁,h₂]

end Transnormal
end Heat.Flows
