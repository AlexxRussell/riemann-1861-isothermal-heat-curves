module

public import Heat.Flows.ObliqueDenominator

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

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

lemma Model.laplacian (h : Model B b α k l) (hx : x ∈ B)
    (hn : denom α (pair r b x) ≠ 0) :
    laplacian b x = forcing α k l (pair r b x) + speed α (pair r b x) * width b x := by
  have hp := (h.positive _ hx).ne'
  obtain ⟨ht,ha,hl⟩ := h.laws _ hx
  simp only [circle,canonical] at ht ha hl
  rw [hl] at ha
  rw [speeds (h.positive _ hx),ht]
  simp only [forcing,speed,denom,pair,cons_val] at hn ⊢
  apply mul_left_cancel₀ hn
  rw [mul_add,div_mul_eq_div_div, mul_div_cancel₀ _ hn,← mul_assoc, mul_div_cancel₀ _ hn]
  field_simp
  linear_combination (r x ^ 2 + α * b x ^ 2) * ha

def channel (α : ℝ) (q : Labels) : Labels := ![0,speed α q]

lemma Model.line (h : Model B b α k l) (hn : ∀ y ∈ B, denom α (pair r b y) ≠ 0) :
    LineChart B r b Transnormal.axis vertical (base (forcing α k l)) (channel α) := by
  refine ⟨h.dom,h.first,h.second,h.reg,?_,h.varies⟩
  intro y hy
  refine ⟨width b y,?_,?_⟩
  · apply three_coords <;>
      simp only [Transnormal.axis,gram,vertical,Split.last,cons_val,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,h.unit _ hy,h.perpendicular _ hy,mul_zero,add_zero,zero_add,mul_one,width]
  rw [Heat.Flows.drift,pair,h.drift _ hy,h.laplacian hy (hn _ hy)]
  funext i
  fin_cases i <;> simp [channel,base,pair,mul_comm]

end Oblique
end Circular
end Transnormal
end Heat.Flows
