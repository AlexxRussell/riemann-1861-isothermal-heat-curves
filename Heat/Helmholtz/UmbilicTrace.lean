module

public import Heat.Helmholtz.UmbilicSphere

@[expose] public section

/-! Trace of a Hessian by projecting each coordinate vector onto a level surface. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {p : Point} {m τ : germs p}

lemma H_left (m a b : germs p) (X Y Z : Vec p) :
    H m (a • X - b • Y) Z = a * H m X Z - b * H m Y Z := by
  have hl : transport (a • X - b • Y) (Line.grad m) =
      a • transport X (Line.grad m) - b • transport Y (Line.grad m) := by
    funext i
    simp only [transport,walk,sub_dotProduct,smul_dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp only [H,hl,sub_dotProduct,smul_dotProduct,smul_eq_mul]

lemma H_right (m a b : germs p) (X Y Z : Vec p) :
    H m Z (a • X - b • Y) = a * H m Z X - b * H m Z Y := by
  simp only [H,dotProduct_sub,dotProduct_smul,smul_eq_mul]

lemma Spherical.projection (h : Spherical m τ) (X : Vec p) :
    let n := Line.grad m
    let C := speed m
    let r := X ⬝ᵥ n
    C^2 * H m X X - (2*C) * (H m n X * r) + H m n n * (r*r) =
      τ * (C^2 * (X ⬝ᵥ X) - C * (r*r)) := by
  dsimp only
  have hz : (speed m • X - (X ⬝ᵥ Line.grad m) • Line.grad m) ⬝ᵥ Line.grad m = 0 := by
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,speed,mul_comm,sub_self]
  have he := h.pure _ _ hz hz
  rw [H_left,H_right,H_right,H_symm m X (Line.grad m)] at he
  simp only [sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (Line.grad m) X] at he
  unfold speed at he ⊢
  linear_combination he

lemma Spherical.diag (h : Spherical m τ) (i : Fin 3) :
    let n := Line.grad m
    let C := speed m
    C^2 * diff (axis i) (n i) - (2*C) * (transport n n i * n i) + H m n n * (n i*n i) =
      τ * (C^2 - C * (n i*n i)) := by
  have he := h.projection (Pi.single i 1)
  simp only [H,dotProduct_single, single_dotProduct,one_mul,mul_one,Pi.single_eq_same,
    transport,walk] at he
  exact he

theorem Spherical.trace (h : Spherical m τ) (hn : speed m ≠ 0) :
    2 * speed m * Line.lap m = 4 * τ * speed m + walk (Line.grad m) (speed m) := by
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ)
    (fun i _ => h.diag i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
  have hl : ∑ i, diff (axis i) (Line.grad m i) = Line.lap m := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hl,←dotProduct,←dotProduct] at he
  rw [speed_diff]
  apply mul_left_cancel₀ hn
  unfold H speed at *
  linear_combination 2 * he

end Heat.Helmholtz.Umbilic
