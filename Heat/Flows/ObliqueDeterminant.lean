module

public import Heat.Flows.ObliqueRows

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

def v (R S : Row) := S.scale - R.scale
def d₁ (R S : Row) (z : ℝ) := S.m z - R.m z
def d₂ (R S : Row) (z : ℝ) := S.scale * S.m z - R.scale * R.m z
def d₃ (R S : Row) (z : ℝ) := S.n z - R.n z

def det (R S T₀ : Row) (z : ℝ) := v R S * d₁ R T₀ z - v R T₀ * d₁ R S z
def top (R S T₀ : Row) (z : ℝ) := d₂ R S z * d₁ R T₀ z - d₂ R T₀ z * d₁ R S z
def rest (R S T₀ : Row) (z : ℝ) := d₃ R S z * d₁ R T₀ z - d₃ R T₀ z * d₁ R S z

lemma subtract (h : Holds R b x) (k : Holds S b x) :
    v R S * axial b x = d₁ R S (b x) * angularSq b x +
      d₂ R S (b x) * verticalSq b x + d₃ R S (b x) := by
  unfold v d₁ d₂ d₃
  unfold Holds at h k
  linear_combination k - h

lemma Triple.eliminate (h : Triple R S T₀ b x) :
    det R S T₀ (b x) * axial b x = top R S T₀ (b x) * verticalSq b x + rest R S T₀ (b x) := by
  unfold det top rest
  have he := subtract h.one.law.self_of_nhds h.two.law.self_of_nhds
  have hf := subtract h.one.law.self_of_nhds h.three.law.self_of_nhds
  linear_combination d₁ R T₀ (b x) * he - d₁ R S (b x) * hf

lemma Triple.left (h : Triple R S T₀ b x) : d₁ R S (b x) ≠ 0 :=
  sub_ne_zero.mpr h.distinct.1.symm

lemma Triple.nonsingular (h : Triple R S T₀ b x) (hd : det R S T₀ (b x) = 0) :
    top R S T₀ (b x) ≠ 0 := by
  have he : top R S T₀ (b x) = (S.scale - T₀.scale)*d₁ R S (b x)*d₁ R T₀ (b x) := by
    unfold top d₁ d₂
    unfold det d₁ v at hd
    linear_combination R.m (b x) * hd
  rw [he]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.scales.2.2) h.left)
    (sub_ne_zero.mpr h.distinct.2.1.symm)

lemma axial_unique (h : Holds R b x) (k : Holds S b x)
    (h' : Holds R b y) (k' : Holds S b y) (hn : d₁ R S (b x) ≠ 0)
    (he : b y = b x) (ha : axial b y = axial b x) (hv : verticalSq b y = verticalSq b x) :
    angularSq b y = angularSq b x := by
  have hz := subtract h' k'
  rw [he,ha,hv] at hz
  exact mul_left_cancel₀ hn (add_right_cancel (add_right_cancel (hz.symm.trans (subtract h k))))

end Oblique
end Circular
end Transnormal
end Heat.Flows
