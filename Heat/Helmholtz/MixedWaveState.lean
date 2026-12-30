module

public import Heat.Helmholtz.MixedWaveTrace
public import Heat.Helmholtz.InputsAuxiliary
public import Heat.Helmholtz.BiWaveState

@[expose] public section

/-! Three rows of spatial derivatives, two for the second mode, and a binary profile. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

open BiWave (Stack stack slot stack_jet stack_lower normal peak)
open Parametric (Extended augmented SpacePlus sensor AvailablePlus)
open Module (finrank)
variable {Ω : Type} {p : Ω → Point} {x : Ω}

abbrev Rows := Σ n : Fin 4, Fin (n.val+1)

abbrev Slot := Fin 5 ⊕ Stack 3 ⊕ Stack 2 ⊕ Rows

abbrev rate (j : Fin 5) : Slot := .inl j
abbrev spatial (w : Stack 3) : Slot := .inr (.inl w)
abbrev right (w : Stack 2) : Slot := .inr (.inr (.inl w))
abbrev value (w : Rows) : Slot := .inr (.inr (.inr w))
abbrev root : Slot := spatial (slot ![] (by decide))
abbrev mode : Slot := right (slot ![] (by decide))

structure Bundle (p : Ω → Point) where
  label : Fin 5 → Ω → ℝ
  R : Batch p
  B : Batch p
  W : ℕ → ℕ → Batch p
  speed : gram R R = W 0 0
  chart : Chart R B W
  drift : lap R = const p (label 0)*R + (const p (label 4) *
    (const p (label 1) - const p (label 0))) * B
  eigen : lap B = const p (label 1)*B

def eta (D : Bundle p) := const p (D.label 4) * (const p (D.label 1) - const p (D.label 0))

def row (D : Bundle p) (n : ℕ) (a : Fin (n+1)) := D.W a.val (n-a.val)

def state (D : Bundle p) : Slot → Batch p :=
  Sum.elim (fun j => const p (D.label j)) (Sum.elim (stack 3 D.R)
    (Sum.elim (stack 2 D.B) (fun w => row D w.1.val w.2)))

lemma row_succ (D : Bundle p) (n : ℕ) (a : Fin (n+1)) (i) :
    d i (row D n a) = row D (n+1) a.succ * d i D.R +
      row D (n+1) a.castSucc * d i D.B := by
  rw [row,D.chart,row,row,Fin.val_succ,Fin.val_castSucc,Nat.succ_sub_succ_eq_sub,
    show n+1-a.val = n-a.val+1 by omega]

lemma knownR (D : Bundle p) : Jet (state D) 3 D.R :=
  stack_jet (c:=spatial) (fun _ => rfl)

lemma knownB (D : Bundle p) : Jet (state D) 2 D.B :=
  stack_jet (c:=right) (fun _ => rfl)

lemma knownW (D : Bundle p) : Prefix (state D) 3 D.W := by
  intro l r h
  let a : Rows := ⟨⟨l+r,by omega⟩,⟨l,by simp⟩⟩
  have he : state D (value a) = D.W l (l+r-l) := rfl
  rw [Nat.add_sub_cancel_left] at he
  rw [←he]
  exact Known.coord _

lemma knownLabel (D : Bundle p) (j) (n : ℕ) :
    Jet (state D) n (const p (D.label j)) :=
  Jet.fixed (Known.coord (s:=state D) (rate j)) (d_const _ _) n

end MixedWave

end Heat.Helmholtz.Rational
