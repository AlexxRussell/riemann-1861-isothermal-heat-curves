module

public import Heat.Helmholtz.WideWaveMode

@[expose] public section

/-! The state consists of the two spatial fifth jets and the four scalar spectral marks. -/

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

abbrev Slot := Fin 4 ⊕ Stack 5 ⊕ Stack 5

abbrev rate (i : Fin 4) : Slot := .inl i
abbrev lhs (w : Stack 5) : Slot := .inr (.inl w)
abbrev rhs (w : Stack 5) : Slot := .inr (.inr w)

def state (D : Source q) : Slot → Batch q :=
  Sum.elim (fun i => const _ (D.marks i)) (Sum.elim (stack 5 D.left) (stack 5 D.right))

lemma knownLabel (D : Source q) (i) : Known (readAt q) (state D) (const _ (D.marks i)) :=
  Known.coord (s:=state D) (rate i)

lemma left_mode (D : Source q) : Mode (state D) lhs D.left (D.marks 0) :=
  ⟨fun _ => rfl,D.left_wave,knownLabel D _⟩

lemma right_mode (D : Source q) : Mode (state D) rhs D.right (D.marks 1) :=
  ⟨fun _ => rfl,D.right_wave,knownLabel D _⟩

lemma faithful (z : SpaceAt (state D) x)
    (h₁ : mode (state D) x lhs z ∈ vanish (q x) 6)
    (h₂ : mode (state D) x rhs z ∈ vanish (q x) 6) : z = 0 := by
  apply Subtype.ext
  funext ⟨i,j⟩
  rcases j with j|j|j
  · have hv : Probe (readAt q) (state D) (slopes (state D)) x z.val := z.property
    have hh : Known (readAt q) (state D) (slopes (state D) (i,rate j)) := by
      change Known _ _ (d i (const q (D.marks j)))
      rw [d_const]
      exact Known.zero
    exact hv.kill hh (Lead.variable (i,rate j))
  · exact low_mode (left_mode D).state z h₁ i j
  exact low_mode (right_mode D).state z h₂ i j

def first (u v : germs p) := front (Ray.minor u v) (Line.grad u) (Line.grad v)

def second (u v : germs p) := back (Ray.minor u v) (Line.grad u) (Line.grad v)

def table (u v : germs p) := matrix (Singular.direction u v) (first u v) (second u v)

end WideWave

end Heat.Helmholtz.Rational
