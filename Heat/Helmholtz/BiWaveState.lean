module

public import Heat.Helmholtz.BiWaveStack

@[expose] public section

/-! State for a transnormal linear combination of two eigenmodes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

open Ray (Path atWord jet_word)
variable {Ω I J : Type} [Fintype J] {p : Ω → Point}
  {s : I → Batch p} {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {f g : Batch p} {n : ℕ} {F G : ℝ}

variable {T : Fifth} {W : Fin 4 → Batch p} {U : Point}

abbrev Slot := Fin 6 ⊕ Stack 4 ⊕ Fin 4
abbrev rate (j : Fin 6) : Slot := .inl j
abbrev spatial (w : Stack 4) : Slot := .inr (.inl w)
abbrev value (j : Fin 4) : Slot := .inr (.inr j)
abbrev root : Slot := spatial (slot ![] (by decide))

structure Bundle (p : Ω → Point) where
  label : Fin 6 → Ω → ℝ
  R : Batch p
  W : Fin 4 → Batch p
  profile : Profile R W
  wave : lap (lap R) =
    (const p (label 0) + const p (label 1))*lap R -
      const p (label 0)*const p (label 1)*R

def state (D : Bundle p) : Slot → Batch p :=
  Sum.elim (fun j => const p (D.label j)) (Sum.elim (stack 4 D.R) D.W)

variable {D : Bundle p}

lemma knownR (D : Bundle p) : Jet (state D) 4 D.R :=
  stack_jet (c:=spatial) (fun _ => rfl)

lemma knownW (D : Bundle p) (j) : Known (readAt p) (state D) (D.W j) :=
  Known.coord (s:=state D) (value j)

lemma knownLabel (D : Bundle p) (j) (n : ℕ) :
    Jet (state D) n (const p (D.label j)) :=
  Jet.fixed (Known.coord (s:=state D) (rate j)) (d_const _ _) n

lemma knownTrace (D : Bundle p) : Jet (state D) 1 (lap (lap D.R)) := by
  rw [D.wave]
  have h : Jet (state D) 1 (lap D.R) := by
    rw [lap_sum]
    exact Jet.sum fun i => (((knownR D).lower i).lower i).down
  exact (((knownLabel D 0 _).add (knownLabel D 1 _)).mul h).sub
    (((knownLabel D 0 _).mul (knownLabel D 1 _)).mul (knownR D).down.down.down)

end BiWave

end Heat.Helmholtz.Rational
