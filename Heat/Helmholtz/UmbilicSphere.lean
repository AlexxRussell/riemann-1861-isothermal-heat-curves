module

public import Heat.Helmholtz.UmbilicCodazzi

@[expose] public section

/-! The umbilic Hessian coefficient is constant in tangent directions preserving the squared normal length. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {p : Point} {m τ : germs p} {X Y : Vec p}

structure Spherical (m τ : germs p) : Prop where
  pure : ∀ X Y : Vec p, X ⬝ᵥ Line.grad m = 0 → Y ⬝ᵥ Line.grad m = 0 →
    H m X Y = τ * (X ⬝ᵥ Y)

lemma two_ne (p : Point) : (2 : germs p) ≠ 0 := by
  intro h
  have he := congrArg (evaluate p) h
  rw [one_add_one_eq_two.symm,map_add,map_one,map_zero] at he
  norm_num at he

lemma Spherical.all (h : Spherical m τ) (hn : speed m ≠ 0)
    (hx : X ⬝ᵥ Line.grad m = 0) (hs : walk X (speed m) = 0) (Z : Vec p) :
    H m X Z = τ * (X ⬝ᵥ Z) := by
  have hh : H m X (Line.grad m) = 0 := by
    rw [speed_diff] at hs
    exact (mul_eq_zero.mp hs).resolve_left (two_ne p)
  have hz : (speed m • Z - (Z ⬝ᵥ Line.grad m) • Line.grad m) ⬝ᵥ Line.grad m = 0 := by
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    unfold speed
    ring
  have he := h.pure X _ hx hz
  unfold H at he hh ⊢
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,hh,hx] at he
  apply mul_left_cancel₀ hn
  linear_combination he

theorem Spherical.constant (h : Spherical m τ) (hn : speed m ≠ 0)
    (hx : X ⬝ᵥ Line.grad m = 0) (hs : walk X (speed m) = 0)
    (hy : Y ⬝ᵥ Line.grad m = 0) (hxy : X ⬝ᵥ Y = 0) (hnz : Y ⬝ᵥ Y ≠ 0) :
    walk X τ = 0 := by
  have hz : H m X Y = 0 := by rw [h.pure X Y hx hy,hxy,mul_zero]
  have hx' := preserve_tangent hy hz
  have hy' := preserve_tangent hx ((H_symm m Y X).trans hz)
  have hc := codazzi m X Y Y
  rw [h.pure Y Y hy hy,hz,walk_zero,sub_zero,walk_mul,walk_dot,
    h.pure _ Y hx' hy,h.pure Y _ hy hx',h.pure _ Y hy' hy,h.all hn hx hs] at hc
  have he := walk_dot Y X Y
  rw [hxy,walk_zero] at he
  apply (mul_eq_zero.mp (show walk X τ * (Y ⬝ᵥ Y) = 0 from ?_)).resolve_right hnz
  linear_combination hc + τ * he

end Heat.Helmholtz.Umbilic
