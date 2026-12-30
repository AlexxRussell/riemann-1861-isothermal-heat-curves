module

public import Heat.Flows.ObliqueData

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

variable {R S T₀ : Row} {K : Data}

def Data.mix (K : Data) (s : ℝ) := K.γ s - K.β s * K.p s

lemma Triple.mix (h : Triple R S T₀ b x) (hd : det R S T₀ (b x) ≠ 0) :
    (data R S T₀).mix (b x) ≠ 0 := by
  let z := b x
  have h₁ : R.m z ≠ slope R S T₀ z := by
    intro he
    have hn := (eq_div_iff hd).mp he
    have hp : (S.scale-T₀.scale)*d₁ R S z*d₁ R T₀ z = 0 := by
      simp only [top,det,v,d₁,d₂] at hn ⊢
      linear_combination -hn
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.scales.2.2) h.left)
      (sub_ne_zero.mpr h.distinct.2.1.symm) hp
  have h₂ : R.scale + firstPart R S T₀ z ≠ 0 := by
    intro he
    have hh : slope R S T₀ z = S.m z := by
      have he' : (v R S * slope R S T₀ z - d₂ R S z) / d₁ R S z = -R.scale :=
        eq_neg_of_add_eq_zero_left (show firstPart R S T₀ z + R.scale = 0 by rw [add_comm,he])
      have hl := (div_eq_iff h.left).mp he'
      apply mul_left_cancel₀ (sub_ne_zero.mpr h.scales.1.symm)
      unfold v d₁ d₂ at hl
      linear_combination hl
    have hq := (div_eq_iff hd).mp hh
    have hn : (R.scale-T₀.scale)*d₁ R S z*(T₀.m z-S.m z) = 0 := by
      simp only [top,det,v,d₁,d₂] at hq ⊢
      linear_combination hq
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.scales.2.1) h.left)
      (sub_ne_zero.mpr h.distinct.2.2.symm) hn
  have he : (data R S T₀).mix (b x) =
      (R.m z - slope R S T₀ z) * (R.scale + firstPart R S T₀ z) := by
    simp only [Data.mix,data,z]
    ring
  rw [he]
  exact mul_ne_zero (sub_ne_zero.mpr h₁) h₂

end Oblique
end Circular
end Transnormal
end Heat.Flows
