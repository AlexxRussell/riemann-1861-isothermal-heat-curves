module

public import Heat.Helmholtz.SingularCodazzi

@[expose] public section

/-! The vertical Gram rate excludes bending of a repeated exceptional characteristic. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ : germs p}

lemma kill_b_normal (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    H X.b X.field (normal X) = 0 := by
  have hh := kill_mix h
  rw [mix,walk_dot,dt_normal k h hx,smul_dotProduct,field_b,smul_zero,zero_add,
    dotProduct_comm] at hh
  exact hh

lemma rotation (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    D (tangent X) X.field ⬝ᵥ tangent X ≠ 0 := by
  intro hz
  have hf := walk_dot (tangent X) X.field (normal X)
  rw [field_normal,walk_zero,dotProduct_comm X.field (D _ _),dp_cross k,add_zero] at hf
  have h₁ : D (tangent X) X.field ⬝ᵥ Line.grad X.b = 0 := by
    change D (tangent X) X.field ⬝ᵥ (width X • Line.grad X.b - mix X • normal X) = 0 at hz
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,←hf,smul_zero,sub_zero,
      smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (width_unit h).ne_zero
  have h₂ : H X.b (tangent X) X.field = 0 := by
    have he := walk_dot (tangent X) X.field (Line.grad X.b)
    rw [field_b,walk_zero,h₁,zero_add,dotProduct_comm] at he
    exact he.symm
  rw [H_symm,tangent,Umbilic.H_right,kill_b_normal k h hx,mul_zero,sub_zero] at h₂
  have h₃ := (mul_eq_zero.mp h₂).resolve_left (width_unit h).ne_zero
  apply h.rate.ne_zero
  rw [Model.t,Umbilic.speed_diff,h₃,mul_zero]

lemma Shape.equal (k : Shape X ρ τ) (h : System M X) (hx : singular X) : ρ = τ :=
  sub_eq_zero.mp ((mul_eq_zero.mp (codazzi k h hx)).resolve_right (rotation k h hx))

theorem no_bend (h : System M X) (hx : singular X) (hc : IsRound X (corrected X)) :
    bend X = 0 := by
  obtain ⟨ρ,τ,k⟩ := shape h hc
  have he := k.gap
  rw [k.equal h hx,sub_self,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (area_unit h).ne_zero

theorem corrected_round (h : System M X) (hx : singular X) (hc : IsRound X (corrected X)) :
    IsRound X (principal X) := by
  constructor
  · rw [corrected_diag h hc,no_bend h hx hc,mul_zero,zero_mul,zero_mul,add_zero]
    exact sub_self _
  rw [principal_symm X X.field,corrected_cross h hc,zero_add]

end Heat.Helmholtz.Singular
