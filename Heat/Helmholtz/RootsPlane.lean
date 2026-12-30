module

public import Heat.Helmholtz.SingularContract

@[expose] public section

/-! The coupling between distinct characteristic covectors leaves no cubic when both drifts are present. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

variable {𝕜 : Type} [Field 𝕜] {A B N : Vec3 𝕜} {R S : Ten3 𝕜} {z w a b c : 𝕜}

def arm (A B : Vec3 𝕜) (z : 𝕜) := A + z • B

lemma arm_cross (A B : Vec3 𝕜) (z : 𝕜) : trans (arm A B z) B = trans A B := by
  simp [Singular.trans,arm]

lemma arm_size (A B : Vec3 𝕜) (z : 𝕜) : size (arm A B z) B = size A B := by
  rw [size,arm_cross]
  rfl

def Coupled (A B : Vec3 𝕜) (R S : Ten3 𝕜) (a b c : 𝕜) :=
  a • part R B B + b • part R B (trans A B) = c • part S B B

lemma cross_only (h : Harmonic R) (k : Harmonic S)
    (hr : rad R (arm A B z)) (hs : rad S (arm A B w))
    (hz : z ≠ w) (he : Coupled A B R S a b c) (hc : c ≠ 0) :
    B ⬝ᵥ part S B B = 0 := by
  have hh := congrArg (fun X => arm A B z ⬝ᵥ X) he
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,Singular.normal_part h hr,mul_zero,
    zero_add] at hh
  have hz₁ := (mul_eq_zero.mp hh.symm).resolve_left hc
  have hz₂ := Singular.normal_part k hs B B
  simp only [arm,add_dotProduct,smul_dotProduct,smul_eq_mul] at hz₁ hz₂
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  linear_combination hz₁-hz₂

lemma of_cross (h : Harmonic R) (hr : rad R (arm A B z)) (hs : size A B ≠ 0)
    (he : Coupled A B R S a b c) (hb : b ≠ 0)
    (hu : B ⬝ᵥ part R B B = 0) (hv : B ⬝ᵥ part S B B = 0) : R = 0 := by
  have hh := congrArg (fun X => B ⬝ᵥ X) he
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hu,hv,mul_zero,zero_add] at hh
  have hh' := (mul_eq_zero.mp hh).resolve_left hb
  rw [Singular.part_symm h B (trans A B),Singular.pair_symm h] at hh'
  have hs' : size (arm A B z) B ≠ 0 := by rwa [arm_size]
  have hx := Singular.zero_of_orthogonal hs' (Singular.normal_part h hr _ _) hu
    (by rwa [arm_cross])
  exact Singular.harmonic_zero_det h hr hs' 1 0 (by simp) (fun i => by simp [hx])

lemma mixed_zero (h : Harmonic R) (hr : rad R (arm A B z)) (hs : size A B ≠ 0)
    (hw : arm A B z ⬝ᵥ arm A B z ≠ 0) (ht : part R B (trans A B) = 0) : R = 0 := by
  have hs' : size (arm A B z) B ≠ 0 := by rwa [arm_size]
  exact Singular.harmonic_zero_det h hr hs' 0 1 (by simpa using hw) (fun i => by simp [arm_cross,ht])

lemma uncoupled (h : Harmonic R) (hr : rad R (arm A B z)) (hs : size A B ≠ 0)
    (he : Coupled A B R S a b c) (hc : c = 0 ∨ S = 0)
    (hd : a^2+(arm A B z ⬝ᵥ arm A B z)*b^2 ≠ 0) : R = 0 := by
  have hs' : size (arm A B z) B ≠ 0 := by rwa [arm_size]
  refine Singular.harmonic_zero_det h hr hs' a b hd ?_
  have hv : c • part S B B = 0 := by
    rcases hc with rfl | rfl
    · exact zero_smul _ _
    funext i
    simp [part,Singular.bil]
  intro i
  rw [arm_cross]
  exact congrFun (he.trans hv) i

end Heat.Helmholtz.Roots
