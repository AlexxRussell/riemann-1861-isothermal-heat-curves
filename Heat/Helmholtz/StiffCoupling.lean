module

public import Heat.Helmholtz.StiffAffine

@[expose] public section

/-! Identification of the exact leading energy coefficient in the one-field chart. -/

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


def bend (r H : germs o) := ∑ i, (Line.grad H i * Line.grad r i + Line.grad r i * Line.grad H i)

def Bundle.C (D : Bundle p) (y : Ω) := coupling (D.field y) (D.field y)

def Bundle.divisor (D : Bundle p) : Batch p := fun y => (D.field y).qinv

lemma Bundle.inverse (D : Bundle p) : D.divisor * D.Q = 1 :=
  funext fun y => (D.field y).invert

lemma Bundle.velocity (D : Bundle p) (H : germs (p x)) :
    D.divisor x * (D.X 2 x * bend (D.r x) H) = terms (D.C x) (Line.grad H) := by
  simp only [Bundle.C,coupling,weight,bend,terms,Fin.sum_univ_three,divisor,Bundle.r,Bundle.X]
  ring

lemma Visible.pressure_four (h : Visible s D k) : Jet s 4 D.Q := by
  have hs := h.size
  exact (Jet.fixed h.delta (d_const _ _) 4).sub
    ((Jet.fixed h.eta (d_const _ _) 4).mul (h.tower (by decide) (by omega)))

lemma Visible.divisor (h : Visible s D k) : Jet s 4 D.divisor := by
  apply h.pressure_four.cancel D.pressure
  rw [mul_comm,D.inverse]
  exact Jet.one

lemma metric_displacement (hr : Sense s u x v 5 D.r H) :
    Sense s u x v 4 D.W (bend (D.r x) H) := by
  have hs := Sense.sum (fun i => (hr.grad i).mul (hr.grad i))
  exact hs

lemma graded_metric (hr : Graded s u x v 2 5 D.r H) :
    Graded s u x v 2 4 D.W (bend (D.r x) H) :=
  Graded.sum (fun i => (hr.grad (by decide) i).mul (hr.grad (by decide) i) (by decide))

lemma speed_order (C : Fin 3 → germs o) {H : germs o} (hh : H ∈ vanish o (n+1)) :
    terms C (Line.grad H) - speed C H ∈ vanish o (n+1) := by
  rw [speed,terms,terms,←Finset.sum_sub_distrib]
  apply sum_mem
  intro i _
  rw [←sub_mul,mul_comm]
  have he : C i - frozen C i ∈ vanish o 0 := Line.zero_jet.mpr (by simp [frozen])
  exact Line.product_order (Line.lower hh _) he

end Stiff

end Heat.Helmholtz.Rational
