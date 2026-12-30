module

public import Heat.Helmholtz.StiffClosed

@[expose] public section

/-! Batched tensor symbols for the scalar chart and their lower derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}

open Ray (Tensor Path Top packet)
open Conic (RingC)
open ScalarJet (P R)
variable {T : Tensor 5}

open Line (expand)
variable {ι : Type*} {U : ι → Batch p} {Y : ι → germs (p x)} {L : germs (p x)}


def Bundle.factor (D : Bundle p) : Batch p := D.divisor * D.X 2

def Bundle.Wind (D : Bundle p) (i : Fin 3) : Batch p :=
  D.factor * (d i D.r + d i D.r)

def step (D : Bundle p) (U : ι → Batch p) (a : ι × Fin 3) : Batch p :=
  d a.2 (U a.1) + d a.2 (U a.1) + const p D.eta * U a.1 * D.Wind a.2

def Bundle.P (D : Bundle p) := step D D.Wind
def Bundle.R (D : Bundle p) := step D D.P

lemma Bundle.wind (D : Bundle p) (y : Ω) (i : Fin 3) : D.Wind i y = D.C y i := rfl

lemma Bundle.quad (D : Bundle p) (y : Ω) (i : Fin 3 × Fin 3) : D.P i y = (D.field y).quad i := by
  rw [Bundle.P,step,Pi.add_apply,Pi.add_apply,←two_mul]
  rfl

lemma Bundle.cubic (D : Bundle p) (y : Ω) (i) : D.R i y = (D.field y).cubic i := by
  rcases i with ⟨j,i⟩
  rw [Bundle.R,step,Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,
    d,←two_mul,D.quad,D.wind]
  rfl

lemma Visible.factor (h : Visible s D k) : Jet s 4 D.factor := by
  have he := h.size
  exact h.divisor.mul (h.tower le_rfl (by omega))

lemma Visible.wind (h : Visible s D k) (i : Fin 3) : Jet s 3 (D.Wind i) :=
  h.factor.down.mul ((h.label.lower i).add (h.label.lower i))

lemma Visible.square (h : Visible s D k) (i : Fin 3 × Fin 3) : Jet s 2 (D.P i) :=
  let ht := h.wind i.1
  ((ht.lower _).add (ht.lower _)).add
    (((Jet.fixed h.eta (d_const _ _) 2).mul ht.down).mul (h.wind _).down)

end Stiff

end Heat.Helmholtz.Rational
