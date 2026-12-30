module

public import Heat.Helmholtz.SingularMetric

@[expose] public section

/-! Tangential variation of the pencil direction and stationarity along the fibre. -/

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

lemma walk_two (V : Vec p) : walk V 2 = 0 := Recovery.fixed_two ⊥ V
lemma walk_one (V : Vec p) : walk V 1 = 0 := walk_const _ 1

lemma kill_a (X : Model p) : walk X.field X.a = 0 := X.fixedA ⊥
lemma kill_b (X : Model p) : walk X.field X.b = 0 := X.fixedB ⊥

lemma kill_row {F : Recovery.Rows p} (hf : Recovery.Tracks X.a X.b F)
    (i j : ℕ) : walk X.field (F i j) = 0 :=
  hf.basic (X.fixedA ⊥) (X.fixedB ⊥) i j

lemma kill_mix (h : System M X) : walk X.field (mix X) = 0 := by
  rw [mix_eq h,kill_row h.trackD]

lemma kill_width (h : System M X) (hx : singular X) : walk X.field (width X) = 0 := by
  rw [width_eq h hx,walk_sub,walk_mul,walk_mul,walk_two,kill_row h.trackC,kill_row h.trackV,
    kill_row h.trackD]
  ring

lemma kill_bend (h : System M X) : walk X.field (bend X) = 0 := by
  simp only [bend,slope,walk_add,walk_mul,kill_row h.trackV]
  ring

lemma area_rate (h : System M X) (hx : singular X) :
    walk X.field (area X) = width X * walk X.field X.t := by
  rw [area_formula,walk_sub,walk_mul,walk_mul,kill_width h hx,kill_mix h]
  ring

lemma walk_normal (X : Model p) (U : Vec p) :
    walk U X.a = U ⬝ᵥ normal X + X.V 0 0 * walk U X.b := by
  simp only [walk,normal,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_add_cancel]

lemma walk_v (h : System M X) (U : Vec p) :
    walk U (X.V 0 0) = slope X * (U ⬝ᵥ normal X) + bend X * walk U X.b := by
  rw [h.trackV.walk,walk_normal]
  simp only [slope,bend,Nat.zero_add]
  ring

lemma bend_formula (h : System M X) : walk (tangent X) (X.V 0 0) = bend X * area X := by
  rw [walk_v h,tangent_normal,mul_zero,zero_add]
  exact congrArg (bend X * ·) (tangent_b X)

lemma basic_normal (h : System M X) (hx : singular X) (hf : walk X.field f = 0) :
    walk X.field (walk (normal X) f) = 0 := by
  have h₀ : walk X.field (walk (normal X) X.b) = 0 := kill_mix h
  have h₁ : walk X.field (walk (normal X) X.a) = 0 := by
    rw [walk_normal,walk_add,walk_mul,h₀,kill_row h.trackV]
    change walk X.field (width X) + _ = 0
    rw [kill_width h hx]
    ring
  let U := D X.field (normal X) - D (normal X) X.field
  have hb : U ⬝ᵥ Line.grad X.b = 0 := by
    change walk U X.b = 0
    rw [show U = _ from rfl,←Umbilic.walk_comm,h₀,kill_b,walk_zero,sub_zero]
  have ha : U ⬝ᵥ Line.grad X.a = 0 := by
    change walk U X.a = 0
    rw [show U = _ from rfl,←Umbilic.walk_comm,h₁,kill_a,walk_zero,sub_zero]
  have hh := Umbilic.walk_comm f X.field (normal X)
  rw [hf,walk_zero,sub_zero] at hh
  rw [hh]
  apply (area_unit h).mul_left_cancel
  change (X.field ⬝ᵥ X.field)*(U ⬝ᵥ Line.grad f) = _
  rw [Model.field,metric_formula,dotProduct_comm (Line.grad X.a) U,
    dotProduct_comm (Line.grad X.b) U,ha,hb]
  change (_ * walk X.field f + _) - _ + _ = _
  rw [hf]
  ring

end Heat.Helmholtz.Singular
