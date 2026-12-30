module

public import Heat.Helmholtz.RecoveryActual

@[expose] public section

/-! A fixed-size jet record for the spatial pair and all normalized coefficients. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

variable {F G K L : Rows p}

variable {M : Law} {X Y : Model p}

abbrev Slots := {e : Fin 3 × Fin 3 // e.1 ≤ e.2}
abbrev Indices := {e : Fin 5 × Fin 5 // e.1.val + e.2.val ≤ 4}

lemma slots_size : Fintype.card Slots = 6 := by decide
lemma indices_size : Fintype.card Indices = 15 := by decide

def Hess (f : germs p) (i j : Fin 3) := evaluate p (Line.grad (Line.grad f j) i)

lemma Hess.comm (f : germs p) (i j : Fin 3) : Hess f i j = Hess f j i :=
  congrArg (evaluate p) (Null.comm _ _ _)

structure Second where
  value : ℝ
  first : Fin 3 → ℝ
  second : Slots → ℝ

def second (f : germs p) : Second :=
  ⟨evaluate p f,fun i => evaluate p (Line.grad f i),fun e => Hess f e.1.1 e.1.2⟩

lemma second_eq (he : second f = second g) : f-g ∈ jet (vanish p 0) 2 := by
  have hv : evaluate p f = evaluate p g := congrArg Second.value he
  have hd (i : Fin 3) : evaluate p (Line.grad f i) = evaluate p (Line.grad g i) :=
    congrFun (congrArg Second.first he) i
  have hh (i j : Fin 3) (hij : i ≤ j) : Hess f i j = Hess g i j :=
    congrFun (congrArg Second.second he) ⟨(i,j),hij⟩
  have hh' (i j : Fin 3) : Hess f i j = Hess g i j := by
    rcases le_total i j with h | h
    · exact hh i j h
    rw [Hess.comm f,Hess.comm g,hh _ _ h]
  have hk (i : Fin 3) : Line.grad (f-g) i ∈ jet (vanish p 0) 0 := by
    rw [at_zero,zero_jet,grad_sub,Pi.sub_apply,map_sub,hd,sub_self]
  apply raise (raise (by rw [at_zero,zero_jet,map_sub,hv,sub_self]) hk)
  intro i
  apply raise (hk i)
  intro j
  rw [at_zero,zero_jet,grad_sub,Pi.sub_apply,grad_sub,Pi.sub_apply,map_sub,sub_eq_zero]
  exact hh' j i

def fourth (F : Rows p) (e : Indices) := evaluate p (F e.1.1.val e.1.2.val)

lemma fourth_eq (he : fourth F = fourth G) : Coeff (vanish p 0) 4 (F-G) := by
  intro i j hij
  rw [Pi.sub_apply,Pi.sub_apply,zero_jet,map_sub,sub_eq_zero]
  exact congrFun he ⟨(⟨i,by omega⟩,⟨j,by omega⟩),hij⟩

structure Stamp where
  a : Second
  b : Second
  C : Indices → ℝ
  D : Indices → ℝ
  U : Indices → ℝ
  V : Indices → ℝ

def Model.stamp (X : Model p) : Stamp :=
  ⟨second X.a,second X.b,fourth X.C,fourth X.D,fourth X.U,fourth X.V⟩

lemma stamp_spatial (he : Y.stamp = X.stamp) : Spatial (vanish p 0) 2 X Y :=
  ⟨second_eq (congrArg Stamp.a he),second_eq (congrArg Stamp.b he)⟩

lemma stamp_label (he : Y.stamp = X.stamp) : Agreement (vanish p 0) 4 X Y :=
  ⟨fourth_eq (congrArg Stamp.C he),fourth_eq (congrArg Stamp.D he),
    fourth_eq (congrArg Stamp.U he),fourth_eq (congrArg Stamp.V he)⟩

end Heat.Helmholtz.Recovery
