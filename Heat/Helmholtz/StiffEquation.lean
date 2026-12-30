module

public import Heat.Helmholtz.StiffFiltered

@[expose] public section

/-! The displaced scalar energy equation survives two traces at leading order. -/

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


def Bundle.pivotAt (D : Bundle p) (y : Ω) := ScalarJet.pivot (D.field y) (D.field y)

lemma divided (D : Bundle p) (x : Ω) (F V Z : germs (p x)) :
    -(D.divisor x) * (Z * D.W x + D.X 2 x * bend (D.r x) F - D.Q x * V) =
      V - terms (D.C x) (Line.grad F) - D.pivotAt x * Z := by
  have he : D.divisor x * D.Q x = 1 := (D.field x).invert
  have ht : D.pivotAt x = D.divisor x * D.W x := by rw [D.kinetic];rfl
  rw [ht,←D.velocity]
  linear_combination V * he

lemma energy_equation (h : Visible s D 8) (hv : Probe (readAt p) s u x v)
    (ha : Lead (readAt p) s u x v (D.X 8) α) (hr : Sense s u x v 5 D.r H)
    (hh : H ∈ vanish (p x) 4) (hl : Line.lap H = 0) :
    Filtered (speed (D.C x) H -
      terms (D.C x) (Line.grad (corrected (D.C x) (D.eta x) H)) -
      D.pivotAt x * signal (D.r x) 8 α 2) 2 := by
  have hb := Ray.grade h.other D.wave h.nu (change_of_label h hr hh) (speed_lap _ hl) 2
  have hw := graded_metric (change_of_drift h hr hh hl)
  have ht := residual (n:=4) h ha (by decide) (by decide) (by decide) hb hw
  obtain ⟨h₁,h₂,h₃⟩ := consequence hv ht
  rw [←divided]
  exact (Filtered.mk h₁ h₂ h₃).mul _

end Stiff

end Heat.Helmholtz.Rational
