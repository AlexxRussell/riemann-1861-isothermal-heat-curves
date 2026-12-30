module

public import Heat.Helmholtz.RecoveryGlobal

@[expose] public section

/-! Coordinates for a harmonic cubic annihilated by a nonzero vector. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Cube Harmonic Kernel metric_formula)

abbrev Vec3 (𝕜 : Type) := Fin 3 → 𝕜
abbrev Mat3 (𝕜 : Type) := Fin 3 → Vec3 𝕜
abbrev Ten3 (𝕜 : Type) := Fin 3 → Mat3 𝕜
abbrev Form := Mat3 ℝ

variable {𝕜 : Type} [Field 𝕜] {R S : Ten3 𝕜} {N B X Y Z : Vec3 𝕜}

def trans (N B : Vec3 𝕜) := N ⨯₃ B
def horiz (N B : Vec3 𝕜) := (N ⬝ᵥ N) • B - (N ⬝ᵥ B) • N
def size (N B : Vec3 𝕜) := trans N B ⬝ᵥ trans N B

def bil (L : Mat3 𝕜) (X Y : Vec3 𝕜) := X ⬝ᵥ fun i => L i ⬝ᵥ Y
def part (R : Ten3 𝕜) (X Y : Vec3 𝕜) : Vec3 𝕜 := fun i => bil (R i) X Y
def rad (R : Ten3 𝕜) (N : Vec3 𝕜) := ∀ i j, N ⬝ᵥ R i j = 0

lemma split (hx : N ⬝ᵥ X = 0) (B Y : Vec3 𝕜) :
    size N B * (X ⬝ᵥ Y) =
    (B ⬝ᵥ X) * (horiz N B ⬝ᵥ Y) + (trans N B ⬝ᵥ X) * (trans N B ⬝ᵥ Y) := by
  simp only [size,trans,metric_formula,hx,horiz,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

lemma split_axis (hx : N ⬝ᵥ X = 0) (B : Vec3 𝕜) (j : Fin 3) :
    size N B * X j = (B ⬝ᵥ X) * horiz N B j + (trans N B ⬝ᵥ X) * trans N B j := by
  simpa using split hx B (Pi.single j 1)

lemma zero_of_orthogonal (hs : size N B ≠ 0) (hx : N ⬝ᵥ X = 0)
    (hb : B ⬝ᵥ X = 0) (ht : trans N B ⬝ᵥ X = 0) : X = 0 := by
  funext j
  apply mul_left_cancel₀ hs
  rw [split_axis hx,hb,ht,Pi.zero_apply,zero_mul,zero_mul,zero_add,mul_zero]

lemma bil_symm (h : Harmonic R) (i : Fin 3) (X Y : Vec3 𝕜) :
    bil (R i) X Y = bil (R i) Y X := by
  simp only [bil,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h.right i k j]
  ring

lemma part_symm (h : Harmonic R) (X Y : Vec3 𝕜) : part R X Y = part R Y X :=
  funext fun i => bil_symm h i X Y

lemma pair_symm (h : Harmonic R) (X Y Z : Vec3 𝕜) :
    X ⬝ᵥ part R Y Z = Y ⬝ᵥ part R X Z := by
  simp only [part,bil,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [h.left k j l]
  ring

lemma normal_part (h : Harmonic R) (hr : rad R N) (X Y : Vec3 𝕜) :
    N ⬝ᵥ part R X Y = 0 := by
  rw [pair_symm h,part_symm h N Y]
  have he : part R Y N = 0 := by
    funext i
    change Y ⬝ᵥ (fun j => R i j ⬝ᵥ N) = 0
    unfold rad at hr
    simp only [dotProduct_comm _ N,hr]
    exact dotProduct_zero _
  rw [he,dotProduct_zero]

end Heat.Helmholtz.Singular
