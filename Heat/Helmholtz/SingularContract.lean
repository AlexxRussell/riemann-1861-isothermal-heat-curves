module

public import Heat.Helmholtz.SingularDecompose

@[expose] public section

/-! The anisotropy of a quadratic form detects a harmonic cubic supported in a plane. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Cube Harmonic Kernel metric_formula)

section Field

variable {𝕜 : Type} [Field 𝕜] {R S : Ten3 𝕜} {N B X Y Z : Vec3 𝕜}

def contract (L : Mat3 𝕜) (R : Ten3 𝕜) (i : Fin 3) := ∑ k, ∑ j, L j k * R i j k
def skew (N B : Vec3 𝕜) (L : Mat3 𝕜) :=
  bil L (horiz N B) (horiz N B) - (N ⬝ᵥ N)*bil L (trans N B) (trans N B)
def shear (N B : Vec3 𝕜) (L : Mat3 𝕜) :=
  bil L (horiz N B) (trans N B) + bil L (trans N B) (horiz N B)
def round (N B : Vec3 𝕜) (L : Mat3 𝕜) := skew N B L = 0 ∧ shear N B L = 0

lemma bil_sum (L : Mat3 𝕜) (X Y : Vec3 𝕜) :
    bil L X Y = ∑ j, ∑ k, X j * (L j k * Y k) := by
  simp only [bil,dotProduct,Finset.mul_sum]

lemma contraction (h : Harmonic R) (hr : rad R N) (hs : size N B ≠ 0)
    (L : Mat3 𝕜) (i : Fin 3) :
    (size N B)^2 * contract L R i =
      skew N B L * part R B B i + shear N B L * part R B (trans N B) i := by
  rw [contract,Finset.sum_comm,skew,shear,sub_mul,add_mul]
  simp only [bil_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm,decompose h hr,trace h hr hs]
  ring

lemma detect (h : Harmonic R) (hr : rad R N) (hs : size N B ≠ 0)
    (h₀ : part R B B = 0) (h₁ : part R B (trans N B) = 0) : R = 0 := by
  funext i j k
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  rw [decompose h hr,trace h hr hs,h₀,h₁]
  simp

lemma harmonic_zero_det (h : Harmonic R) (hr : rad R N) (hs : size N B ≠ 0)
    (a b : 𝕜) (hd : a^2+(N ⬝ᵥ N)*b^2 ≠ 0)
    (hv : ∀ i, a * part R B B i + b * part R B (trans N B) i = 0) : R = 0 := by
  let X := part R B B
  let Y := part R B (trans N B)
  let T := trans N B
  have ht (Z : Vec3 𝕜) : a * (Z ⬝ᵥ X) + b * (Z ⬝ᵥ Y) = 0 := by
    have hh : a • X + b • Y = 0 := funext hv
    rw [←smul_eq_mul,←smul_eq_mul,←dotProduct_smul,←dotProduct_smul,←dotProduct_add,hh,
      dotProduct_zero]
  have he₁ : B ⬝ᵥ Y = T ⬝ᵥ X := by
    dsimp [X,Y,T]
    rw [part_symm h B (trans N B),pair_symm h]
  have he₂ : T ⬝ᵥ Y = -(N ⬝ᵥ N) * (B ⬝ᵥ X) := by
    have hT : part R T T = (-(N ⬝ᵥ N)) • X := funext (trace h hr hs)
    rw [show Y = part R B T from rfl,pair_symm h,hT,dotProduct_smul,smul_eq_mul]
  have hb := ht B
  have hc := ht T
  rw [he₁] at hb
  rw [he₂] at hc
  have h₀ : B ⬝ᵥ X = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination a*hb-b*hc
  have h₁ : T ⬝ᵥ X = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination (N ⬝ᵥ N)*b*hb+a*hc
  exact detect h hr hs (zero_of_orthogonal hs (normal_part h hr _ _) h₀ h₁)
    (zero_of_orthogonal hs (normal_part h hr _ _) (he₁.trans h₁) (by rw [he₂,h₀,mul_zero]))

end Field

variable {R S : Cube} {N B X Y Z : Point}

lemma normal_pos (hs : size N B ≠ 0) : 0 < N ⬝ᵥ N := by
  apply dot_pos
  rintro rfl
  simp [size,trans] at hs

lemma harmonic_zero (h : Harmonic R) (hr : rad R N) (hs : size N B ≠ 0)
    (a b : ℝ) (he : ¬ (a = 0 ∧ b = 0))
    (hv : ∀ i, a * part R B B i + b * part R B (trans N B) i = 0) : R = 0 := by
  have hd : a^2+(N ⬝ᵥ N)*b^2 ≠ 0 := by
    have := normal_pos hs
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := fun hb => he ⟨ha,hb⟩
      positivity
    positivity
  exact harmonic_zero_det h hr hs a b hd hv

end Heat.Helmholtz.Singular
