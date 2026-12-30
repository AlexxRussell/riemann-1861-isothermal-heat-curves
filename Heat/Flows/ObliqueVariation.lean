module

public import Heat.Flows.ObliqueNormalize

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

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

lemma Region.variation (h : Region B b N) (hx : x ∈ B)
    (hv : ∀ᶠ y in 𝓝 x, r y = r x → b y = b x → verticalSq b y = verticalSq b x) :
    False := by
  apply Surface.Frame.variation h.toFrame hx
  filter_upwards [h.dom.mem_nhds hx,hv] with y hy hh hr he
  have hd := hh hr he
  rw [speeds (h.positive _ hy),speeds (h.positive _ hx),(h.laws _ hy).1,(h.laws _ hx).1,hd,hr,he]

lemma Region.vertical (h : Region B b N) (hx : x ∈ B) :
    ∃ y ∈ arc r b B x, verticalSq b y ≠ verticalSq b x := by
  by_contra! hh
  have he (y) (hy : y ∈ arc r b B x) : gram r b y = gram r b x := by
    obtain ⟨hb,hr,hb'⟩ := on_arc hy
    have hv : width b y = width b x := by
      rw [speeds (h.positive _ hb),speeds (h.positive _ hx),(h.laws _ hb).1,(h.laws _ hx).1,
        hh _ hy,hr,hb']
    unfold width at hv
    rw [gram,gram,h.unit _ hb,h.unit _ hx,h.perpendicular _ hb,h.perpendicular _ hx,hv]
  have hr := h.varies _ Subset.rfl h.dom x hx
  have hk : arcRank r b B x = 1 := rankOn_one (fun _ hy _ hz => (he _ hy).trans (he _ hz).symm)
  omega

lemma vertical_ana (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (verticalSq b) x :=
  (show AnalyticAt ℝ (coordinate 2 b) x from anaCoord (anaGrad hb) 2).pow 2

lemma Region.third (h : Region B b N) (hx : x ∈ B) :
    ∃ y ∈ arc r b B x, ∃ z ∈ arc r b B x, verticalSq b x ≠ verticalSq b y ∧
      verticalSq b z = (verticalSq b x + verticalSq b y)/2 := by
  let V := verticalSq b
  have hc : IsPreconnected (arc r b B x) := isPreconnected_connectedComponentIn
  have hv : ContinuousOn V (arc r b B x) :=
    fun _ hy => (vertical_ana (h.second _ (on_arc hy).1)).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hn⟩ := h.vertical hx
  have hh : (V x + V y)/2 ∈ V '' arc r b B x := by
    rcases le_total (V x) (V y) with he|he
    · exact hc.intermediate_value (mem_arc _ _ hx) hy hv ⟨by linarith,by linarith⟩
    exact hc.intermediate_value hy (mem_arc _ _ hx) hv ⟨by linarith,by linarith⟩
  obtain ⟨z,hz,he⟩ := hh
  exact ⟨y,hy,z,hz,hn.symm,he⟩

lemma quadratic_zero {a b c x y z : ℝ} (hn : x ≠ y) (hz : z = (x+y)/2)
    (h₁ : a*x^2+b*x+c = 0) (h₂ : a*y^2+b*y+c = 0) (h₃ : a*z^2+b*z+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  subst z
  have ha : a * (x-y)^2 = 0 := by linear_combination 2*h₁ + 2*h₂ - 4*h₃
  have h := (mul_eq_zero.mp ha).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hn))
  subst a
  have hb : b * (x-y) = 0 := by linear_combination h₁ - h₂
  have he := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨rfl,he,by simpa [he] using h₁⟩

lemma Region.compare (h : Region B b N) (hx : x ∈ B)
    (he : ∀ᶠ y in 𝓝 x, b y = b x →
      α * verticalSq b y ^ 2 + β * verticalSq b y + γ = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨U,ho,_,hu,hs⟩ := neighborhood_ball ((h.dom.eventually_mem hx).and he)
  obtain ⟨y,hy,z,hz,hn,hv⟩ := (h.restrict ho (fun _ hw => (hs _ hw).1)).third hu
  exact quadratic_zero hn hv (he.self_of_nhds rfl)
    ((hs _ (on_arc hy).1).2 (on_arc hy).2.2) ((hs _ (on_arc hz).1).2 (on_arc hz).2.2)

end Oblique
end Circular
end Transnormal
end Heat.Flows
