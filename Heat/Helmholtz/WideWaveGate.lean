module

public import Heat.Helmholtz.WideWaveBudget

@[expose] public section

/-! The four constant marks and the two decoded modes determine the full spectral and rank guard. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Ray (packet Path Tensor slice atWord)
open BiWave (Stack stack slot)
open Parametric (SpaceAt Ends slopes eye Available)
open ConstantMode (Source)
variable {Ω : Type} {q : Ω → Point} {x : Ω} {D : Source q}
open ConstantMode (gate guardAt constants gaps Guard Pair Local)
open Realize (Send Transfer)
open Parametric (field first_order)
variable {o : Point} {T : Slot → germs o} {y : Slot → ℝ}
  {I : Type} {s : I → Batch q} {φ : Transfer s o}

abbrev left : Slot := lhs (slot ![] (by decide))
abbrev right : Slot := rhs (slot ![] (by decide))

def labels {R : Type} (y : Slot → R) := y ∘ rate

def Result (y : Slot → ℝ) (T : Slot → germs o) :=
  let m := labels y
  Pair (m 0) (m 1) (m 2) (m 3) (T left) (T right) ∧
    Local (m 0) (m 1) (m 2) (m 3) (T left) (T right)

def check : Ray.Test Slot := fun _ T =>
  gaps (labels T) * gate (T left) (T right)

def gateData (D : Source q) : Batch q :=
  gaps (constants D) * guardAt D.left D.right

lemma check_good (D : Source q) : Good (readAt q) (gateData D) :=
  (ConstantMode.gaps_good D).mul D.guard

lemma check_carries (D : Source q) : Ray.Carries (state D) (gateData D) check := by
  intro I s o φ T h
  have hm (j) : Send φ (constants D j) (labels T j) := h (rate j)
  exact (ConstantMode.send_gaps hm).mul (ConstantMode.send_gate (h left) (h right))

lemma check_known (D : Source q) : Known (readAt q) (field (state D)) (gateData D) := by
  have hm (j) : Known (readAt q) (field (state D)) (constants D j) :=
    Known.coord (s:=field (state D)) (Sum.inl (rate j))
  have ha := first_order (BiWave.stack_jet (left_mode D).state)
  have hb := first_order (BiWave.stack_jet (right_mode D).state)
  exact (ConstantMode.known_gaps hm).mul (ConstantMode.known_guard (ha.le (by decide))
    (hb.le (by decide)))

lemma realize (h : ∀ j, Send φ (state D j) (T j)) (hm : ∀ j, evaluate o (T j) = y j)
    (hg : evaluate o (check o T) ≠ 0) : Result y T := by
  have hh : ConstantMode.Carries φ D (labels y) (T left) (T right) := by
    refine ⟨fun j => ?_,h left,h right⟩
    exact (show Send φ (constants D j) _ from h (rate j)).rate (hm _)
  rw [check,map_mul,ConstantMode.gaps_values
    (show ∀ j, evaluate o (labels T j) = labels y j from fun _ => hm _),
    mul_ne_zero_iff,ConstantMode.gaps_ne,ConstantMode.gate_iff] at hg
  have hp := hh.pair hg.1 hg.2
  exact ⟨hp,hp.localize⟩

end WideWave

end Heat.Helmholtz.Rational
