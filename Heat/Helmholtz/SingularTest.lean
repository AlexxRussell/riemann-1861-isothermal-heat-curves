module

public import Heat.Helmholtz.SingularContract

@[expose] public section

/-! Two ways to detect a cubic on the tangent plane, using either its contraction with a nonisotropic form or both of its anisotropies. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Cube Harmonic Kernel metric_formula)

variable {R S : Cube} {N B X Y Z : Point}

theorem anisotropic (h : Harmonic R) (hr : rad R N) (hs : size N B ≠ 0)
    {L : Form} (hl : ¬ round N B L) (hc : ∀ i, contract L R i = 0) : R = 0 := by
  apply harmonic_zero h hr hs _ _ hl
  intro i
  rw [←contraction h hr hs,hc,mul_zero]

lemma bil_horiz (h : Harmonic R) (hr : rad R N) (B X : Point) (i : Fin 3) :
    bil (R i) (horiz N B) X = (N ⬝ᵥ N)*bil (R i) B X := by
  have he : bil (R i) X N = 0 := by
    unfold rad at hr
    simp only [bil,dotProduct_comm _ N,hr]
    exact dotProduct_zero _
  have hz := (bil_symm h i N X).trans he
  simp only [horiz,bil,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hz ⊢
  rw [hz,mul_zero,sub_zero]

theorem tangential (h : Harmonic R) (hr : rad R N) (hs : size N B ≠ 0)
    (hh : ∀ i, round N B (R i)) : R = 0 := by
  have hn := (normal_pos hs).ne'
  apply detect h hr hs
  · funext i
    have ht := trace h hr hs i
    change bil (R i) (trans N B) (trans N B) = -(N ⬝ᵥ N)*bil (R i) B B at ht
    have he := (hh i).1
    rw [skew,bil_horiz h hr,bil_symm h i B,bil_horiz h hr,ht] at he
    change bil (R i) B B = 0
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination he / 2
  funext i
  have he := (hh i).2
  rw [shear,bil_symm h i (trans N B),bil_horiz h hr] at he
  change bil (R i) B (trans N B) = 0
  apply mul_left_cancel₀ hn
  linear_combination he / 2

end Heat.Helmholtz.Singular
