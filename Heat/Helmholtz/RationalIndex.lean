module

public import Heat.Helmholtz.RationalMode

@[expose] public section

/-! An explicit 87-coordinate state including all three eigenvalues and only four profile coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)

abbrev Position := Unit ⊕ Fin 3 ⊕ Slots
abbrev Index := Fin 3 ⊕ (Bool × Position) ⊕ (Fin 4 × Indices) ⊕ Fin 4

lemma index_card : Fintype.card Index = 87 := by
  simp only [Index,Position,Fintype.card_sum,Fintype.card_prod,Recovery.indices_size,
    Recovery.slots_size,Fintype.card_fin,Fintype.card_unit,Fintype.card_bool]

structure Family (p : Ω → Point) where
  X : Collection p
  k : ChartType
  μ : Ω → ℝ
  ν : Ω → ℝ
  σ : Ω → ℝ
  law : ∀ x, X.law x = k.law (μ x) (ν x)
  F : ℕ → ℕ → Batch p
  mode : Mode X F σ

def position (f : Batch p) : Position → Batch p
  | .inl _ => f
  | .inr (.inl i) => d i f
  | .inr (.inr e) => d e.1.1 (d e.1.2 f)

def spectrum (H : Family p) : Fin 3 → Batch p := ![const p H.μ, const p H.ν, const p H.σ]

def component (H : Family p) (b : Bool) := if b then H.X.b else H.X.a

def tables (H : Family p) : Fin 4 → ℕ → ℕ → Batch p :=
  ![H.X.C,H.X.D,H.X.U,H.X.V]

def mode (H : Family p) : Fin 4 → Batch p :=
  ![H.F 0 0,H.F 1 0,H.F 0 1,pivot H.X H.F]

def state (H : Family p) : Index → Batch p
  | .inl i => spectrum H i
  | .inr (.inl (b,q)) => position (component H b) q
  | .inr (.inr (.inl (i,e))) => tables H i e.1.1.val e.1.2.val
  | .inr (.inr (.inr i)) => mode H i

end Heat.Helmholtz.Rational
