module

public import Heat.Helmholtz.ConstantSend

@[expose] public section

/-! The common source of ordinary rank-three pairs with a constant third mode. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Null (germs)
open Line (evaluate)
open Realize (Send Transfer)
variable {Ω I : Type} {p : Ω → Point} {o : Point}
  {s : I → Batch p} {φ : Transfer s o}
  {f g : Batch p} {u v : germs o} {a b : Scalar} {μ ν σ c : ℝ}

structure Source (p : Ω → Point) where
  left : Batch p
  right : Batch p
  marks : Fin 4 → Ω → ℝ
  pair : ∀ x, Pair (marks 0 x) (marks 1 x) (marks 2 x) (marks 3 x) (left x) (right x)

def Distinct (y : Fin 4 → ℝ) := y 0 ≠ y 1 ∧ y 0 ≠ y 2 ∧ y 1 ≠ y 2

structure Carries (φ : Transfer s o) (H : Source p) (y : Fin 4 → ℝ) (u v : germs o) : Prop where
  labels : ∀ i, Send φ (const p (H.marks i)) (Null.const o (y i))
  left : Send φ H.left u
  right : Send φ H.right v

variable {H : Source p} {y : Fin 4 → ℝ}

lemma Source.left_wave (H : Source p) : lap H.left = const p (H.marks 0)*H.left :=
  funext fun x => (H.pair x).first

lemma Source.right_wave (H : Source p) : lap H.right = const p (H.marks 1)*H.right :=
  funext fun x => (H.pair x).second

lemma Source.volume_zero (H : Source p) : torsion H.left H.right = 0 :=
  funext fun x => (torsion_at H.left H.right x).trans (H.pair x).plane

lemma Carries.pair (h : Carries φ H y u v) (hd : Distinct y) (hr : Guard u v) :
    Pair (y 0) (y 1) (y 2) (y 3) u v := by
  refine ⟨hd,?_,h.left.lap.eq ((h.labels 0).mul h.left) H.left_wave,
    h.right.lap.eq ((h.labels 1).mul h.right) H.right_wave,
    (send_volume h.left h.right).eq (Send.zero _) H.volume_zero,hr⟩
  have hz : const p (H.marks 2)*const p (H.marks 3) = 0 := by
    funext x
    change Null.const (p x) (H.marks 2 x) * Null.const (p x) (H.marks 3 x) = 0
    rw [←map_mul,(H.pair x).constant,map_zero]
  have he := ((h.labels 2).mul (h.labels 3)).eq (Send.zero _) hz
  rw [←map_mul] at he
  exact (congrArg (evaluate o) he).trans (map_zero _)

end ConstantMode

end Heat.Helmholtz.Rational
