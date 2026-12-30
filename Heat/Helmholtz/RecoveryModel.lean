module

public import Heat.Helmholtz.RecoveryLinear

@[expose] public section

/-! Two label functions satisfy a common constant linear drift and a normalized one-dimensional Gram law. -/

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

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v : germs p}
  {A B V : Vec p} {m n k : ℕ}

variable {F G K L : Rows p}

structure Law where
  aa : ℝ
  ab : ℝ
  ba : ℝ
  bb : ℝ

structure Model (p : Point) where
  a : germs p
  b : germs p
  C : Rows p
  D : Rows p
  U : Rows p
  V : Rows p

namespace Model

def t (X : Model p) := speed X.b
def field (X : Model p) := Line.grad X.a ⨯₃ Line.grad X.b
def core (X : Model p) := flat X.field

end Model

structure System (M : Law) (X : Model p) : Prop where
  frame : Frame (Line.grad X.a) (Line.grad X.b) (X.C 0 0) (X.D 0 0) (X.U 0 0) (X.V 0 0) X.t
  rate : IsUnit (walk X.field X.t)
  lapA : Line.lap X.a = const p M.aa * X.a + const p M.ab * X.b
  lapB : Line.lap X.b = const p M.ba * X.a + const p M.bb * X.b
  trackC : Tracks X.a X.b X.C
  trackD : Tracks X.a X.b X.D
  trackU : Tracks X.a X.b X.U
  trackV : Tracks X.a X.b X.V

structure Spatial (I : Ideal (germs p)) (n : ℕ) (X Y : Model p) : Prop where
  first : Y.a - X.a ∈ jet I n
  last : Y.b - X.b ∈ jet I n

structure Agreement (I : Ideal (germs p)) (n : ℕ) (X Y : Model p) : Prop where
  first : Coeff I n (Y.C-X.C)
  mixed : Coeff I n (Y.D-X.D)
  slope : Coeff I n (Y.U-X.U)
  cross : Coeff I n (Y.V-X.V)

variable {M : Law} {X Y : Model p}

lemma Spatial.le (h : Spatial I n X Y) (hk : k ≤ n) : Spatial I k X Y :=
  ⟨small h.first hk,small h.last hk⟩

lemma Agreement.le (h : Agreement I n X Y) (hk : k ≤ n) : Agreement I k X Y :=
  ⟨h.first.le hk,h.mixed.le hk,h.slope.le hk,h.cross.le hk⟩

lemma Spatial.high (h : Spatial I (n+1) X Y) (hx : System M X) (hy : System M Y) :
    High I n (Y.a-X.a) ∧ High I n (Y.b-X.b) := by
  have hl (r s : ℝ) : const p r * Y.a + const p s * Y.b -
      (const p r * X.a + const p s * X.b) ∈ jet I n := by
    convert (jet I n).add_mem ((jet I n).mul_mem_left (const p r) (down h.first))
      ((jet I n).mul_mem_left (const p s) (down h.last)) using 1
    ring
  exact ⟨⟨h.first, by rw [lap_sub,hx.lapA,hy.lapA]; exact hl _ _⟩,
    ⟨h.last, by rw [lap_sub,hx.lapB,hy.lapB]; exact hl _ _⟩⟩

lemma Model.fixedA (X : Model p) (I : Ideal (germs p)) : Fixed I X.field X.a := by
  rw [Fixed,walk,field,dotProduct_comm,dot_self_cross]
  exact I.zero_mem

lemma Model.fixedB (X : Model p) (I : Ideal (germs p)) : Fixed I X.field X.b := by
  rw [Fixed,walk,field,dotProduct_comm,dot_cross_self]
  exact I.zero_mem

lemma Model.stable (X : Model p) : Stable X.core X.field := fun _ h => Recovery.stable h

lemma System.pencil (hx : System M X) : Pencil X.core X.field (X.C 0 0)
    (X.D 0 0) (X.U 0 0) (X.V 0 0) X.t :=
  ⟨X.stable,hx.rate,hx.trackC.basic (X.fixedA _) (X.fixedB _) 0 0,
    hx.trackD.basic (X.fixedA _) (X.fixedB _) 0 0,hx.trackU.basic (X.fixedA _) (X.fixedB _) 0 0,
    hx.trackV.basic (X.fixedA _) (X.fixedB _) 0 0,hx.frame.resultant⟩

end Heat.Helmholtz.Recovery
