module

public import Heat.Helmholtz.ReducedAlgebra

@[expose] public section

/-! Keep the 83 base entries in every branch. Constant and dependent profiles need one or two further entries. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}

inductive Kind where
  | zero
  | fixed
  | left
  | right

def dependent : ChartType → Kind
  | .direct | .sheared => .left
  | .swapped => .right

def extra : Kind → ℕ
  | .zero => 0
  | .fixed => 1
  | .left | .right => 2

abbrev Slot (b : Kind) := Fin 3 ⊕ (Bool × Position) ⊕ (Fin 4 × Indices) ⊕ Fin (extra b)

lemma card (b) : Fintype.card (Slot b) = 83 + extra b := by
  simp only [Slot,Position,Fintype.card_sum,Fintype.card_prod,Recovery.indices_size,
    Recovery.slots_size,Fintype.card_fin,Fintype.card_unit,Fintype.card_bool]
  omega

lemma dimensions (k : ChartType) : Fintype.card (Slot .zero) = 83 ∧
    Fintype.card (Slot .fixed) = 84 ∧ Fintype.card (Slot (dependent k)) = 85 := by
  rw [card,card,card]
  cases k <;> exact ⟨rfl,rfl,rfl⟩

def select (b : Kind) (i : Fin (extra b)) : Fin 4 :=
  if i.val = 0 then 0 else match b with
    | .right => 2
    | _ => 1

def keep (b : Kind) : Slot b → Index
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr (.inl j)) => .inr (.inr (.inl j))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr (select b i)))

def fill {b : Kind} (t : Slot b → ℝ) : Index → ℝ
  | .inl i => t (.inl i)
  | .inr (.inl j) => t (.inr (.inl j))
  | .inr (.inr (.inl j)) => t (.inr (.inr (.inl j)))
  | .inr (.inr (.inr _)) => 0

lemma regular (b : Kind) (t : Index → ℝ) : Regular (fill (t ∘ keep b)) ↔ Regular t := Iff.rfl

lemma rate_eq (b : Kind) (t : Index → ℝ) (i : Fin 3) : rate (fill (t ∘ keep b)) i = rate t i := rfl

def Flag {R : Type*} [Zero R] (t : Index → R) : Kind → Prop
  | .zero => modeAt t 0 = 0 ∧ modeAt t 1 = 0 ∧ modeAt t 2 = 0
  | .fixed => modeAt t 1 = 0 ∧ modeAt t 2 = 0
  | .left => modeAt t 2 = 0
  | .right => modeAt t 1 = 0

lemma flag_send {u : Index → Batch p} {t : Index → germs o} {b : Kind}
    (h : ∀ j, Send φ (u j) (t j)) (hf : Flag u b) : Flag t b := by
  have he (i) (hz : modeAt u i = 0) : modeAt t i = 0 := (h _).eq (Send.zero _) hz
  cases b with
  | zero => exact ⟨he 0 hf.1,he 1 hf.2.1,he 2 hf.2.2⟩
  | fixed => exact ⟨he 1 hf.1,he 2 hf.2⟩
  | left => exact he 2 hf
  | right => exact he 1 hf

end Reduced

end Heat.Helmholtz.Rational
