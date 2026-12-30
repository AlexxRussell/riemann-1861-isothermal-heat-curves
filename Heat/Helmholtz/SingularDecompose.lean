module

public import Heat.Helmholtz.SingularPlane

@[expose] public section

/-! Reconstruct each component of the cubic from its tangential contractions. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Cube Harmonic Kernel metric_formula)

variable {𝕜 : Type} [Field 𝕜] {R S : Ten3 𝕜} {N B X Y Z : Vec3 𝕜}

lemma one (h : Harmonic R) (hr : rad R N) (B : Vec3 𝕜) (i j : Fin 3) (X : Vec3 𝕜) :
    size N B * (X ⬝ᵥ R i j) =
      part R X B i * horiz N B j + part R X (trans N B) i * trans N B j := by
  have he : N ⬝ᵥ (fun k => X ⬝ᵥ R i k) = 0 := by
    have hx : (fun k => X ⬝ᵥ R i k) = (fun k => R i k ⬝ᵥ X) :=
      funext fun _ => dotProduct_comm _ _
    rw [hx]
    change bil (R i) N X = 0
    rw [bil_symm h]
    change X ⬝ᵥ (fun k => R i k ⬝ᵥ N) = 0
    unfold rad at hr
    simp only [dotProduct_comm _ N,hr]
    exact dotProduct_zero _
  have hh := split_axis he B j
  have hx : (fun k => X ⬝ᵥ R i k) = (fun k => R i k ⬝ᵥ X) :=
    funext fun _ => dotProduct_comm _ _
  rw [hx] at hh
  rw [part_symm h X B,part_symm h X (trans N B)]
  exact hh

lemma decompose (h : Harmonic R) (hr : rad R N) (B : Vec3 𝕜) (i j k : Fin 3) :
    (size N B)^2 * R i j k =
      part R B B i * (horiz N B j * horiz N B k) +
      part R B (trans N B) i * (horiz N B j * trans N B k + trans N B j * horiz N B k) +
      part R (trans N B) (trans N B) i * (trans N B j * trans N B k) := by
  rw [sq,mul_assoc,split_axis (hr i j),mul_add,←mul_assoc,←mul_assoc (size N B),one h hr,
    one h hr,part_symm h (trans N B) B]
  ring

lemma transverse (N B : Vec3 𝕜) : horiz N B ⬝ᵥ trans N B = 0 := by
  simp only [horiz,trans,sub_dotProduct,smul_dotProduct,dot_self_cross,dot_cross_self,
    smul_zero,sub_zero]

lemma horiz_size (N B : Vec3 𝕜) : horiz N B ⬝ᵥ horiz N B = (N ⬝ᵥ N) * size N B := by
  simp only [horiz,size,trans,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,cross_dot_cross,dotProduct_comm B N]
  ring

lemma trace (h : Harmonic R) (hr : rad R N) (hs : size N B ≠ 0) (i : Fin 3) :
    part R (trans N B) (trans N B) i = -(N ⬝ᵥ N)*part R B B i := by
  have hh := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) (f:=fun j => size N B ^ 2*R i j j)
    (by rfl) (fun j _ => decompose h hr B i j j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,h.trace,mul_zero] at hh
  change 0 = part R B B i * (horiz N B ⬝ᵥ horiz N B) +
    part R B (trans N B) i * ((horiz N B ⬝ᵥ trans N B)+(trans N B ⬝ᵥ horiz N B)) +
    part R (trans N B) (trans N B) i * size N B at hh
  rw [horiz_size,dotProduct_comm (trans N B),transverse,zero_add,mul_zero,add_zero] at hh
  apply mul_right_cancel₀ hs
  linear_combination -hh

end Heat.Helmholtz.Singular
