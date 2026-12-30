module

public import Heat.Flows.ObliqueSlice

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

variable {R S T₀ : Row}

structure Triple (R S T₀ : Row) (b : Scalar) (x : Point) : Prop where
  one : Valid R b x
  two : Valid S b x
  three : Valid T₀ b x
  scales : R.scale ≠ S.scale ∧ R.scale ≠ T₀.scale ∧ S.scale ≠ T₀.scale
  distinct : R.m (b x) ≠ S.m (b x) ∧ R.m (b x) ≠ T₀.m (b x) ∧ S.m (b x) ≠ T₀.m (b x)

lemma Drift.triple (h : Drift B b C D) (hx : x ∈ B) (hc : step e₁ C (pair r b x) ≠ 0) :
    ∃ R S T₀, Triple R S T₀ b x := by
  let φ := fun t : ℝ => C ![t,b x]
  have hd : HasDerivAt φ (step e₁ C (pair r b x)) (r x) :=
    first_deriv (h.speedAnalytic _ (mem_image_of_mem (pair r b) hx))
  obtain ⟨s,hs,hs'⟩ := different hd hc (h.near hx)
  obtain ⟨t,⟨ht,ht'⟩,hn⟩ := different hd hc ((h.near hx).and (hd.continuousAt.eventually_ne hs'))
  have ne (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hφ : φ u ≠ φ v) : u^2 ≠ v^2 :=
    fun e => hφ (congrArg φ ((sq_eq_sq₀ hu.le hv.le).mp e))
  have hr := h.positive _ hx
  exact ⟨slice C D (r x),slice C D s,slice C D t,(h.near hx).self_of_nhds.2,hs.2,ht.2,
    ⟨ne _ _ hr hs.1 hs',ne _ _ hr ht.1 hn,ne _ _ hs.1 ht.1 ht'.symm⟩,hs',hn,ht'.symm⟩

lemma Valid.near (h : Valid R b x) (hb : ContinuousAt b x) : ∀ᶠ y in 𝓝 x, Valid R b y := by
  filter_upwards [hb.eventually h.left.eventually_analyticAt,hb.eventually h.right.eventually_analyticAt,
    eventually_eventually_nhds.mpr h.law] with y hm hn hv
  exact ⟨hm,hn,hv⟩

lemma Triple.near (h : Triple R S T₀ b x) (hb : ContinuousAt b x) :
    ∀ᶠ y in 𝓝 x, Triple R S T₀ b y := by
  have h₁ := h.one.left.continuousAt.comp hb
  have h₂ := h.two.left.continuousAt.comp hb
  have h₃ := h.three.left.continuousAt.comp hb
  filter_upwards [h.one.near hb,h.two.near hb,h.three.near hb,
    (h₁.sub h₂).eventually_ne (sub_ne_zero.mpr h.distinct.1),
    (h₁.sub h₃).eventually_ne (sub_ne_zero.mpr h.distinct.2.1),
    (h₂.sub h₃).eventually_ne (sub_ne_zero.mpr h.distinct.2.2)] with y h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₄,h₅,h₆,h.scales,sub_ne_zero.mp h₇,sub_ne_zero.mp h₈,sub_ne_zero.mp h₉⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
