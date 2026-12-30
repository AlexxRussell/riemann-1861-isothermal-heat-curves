module

public import Heat.Helmholtz.RealizeOpen

@[expose] public section

/-! Transport the two Gram equations and the normal constancy of each label function and of the completing mode. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

lemma Send.vertical {h : Batch p} (ha : Send φ f a) (hb : Send φ g b) (hc : Send φ h c) :
    Send φ (walk (vector f ⨯₃ vector g) h) (Realize.vertical a b c) := by
  have hk (i : Fin 3) : Send φ ((vector f ⨯₃ vector g) i)
      ((Line.grad a ⨯₃ Line.grad b) i) := by
    fin_cases i
    · exact ((ha.grad 1).mul (hb.grad 2)).sub ((ha.grad 2).mul (hb.grad 1))
    · exact ((ha.grad 2).mul (hb.grad 0)).sub ((ha.grad 0).mul (hb.grad 2))
    exact ((ha.grad 0).mul (hb.grad 1)).sub ((ha.grad 1).mul (hb.grad 0))
  exact Send.sum fun i => (hk i).mul (hc.grad i)

lemma Represents.fixed (h : Represents φ H t) (i : Fin 4) :
    vertical (base t false) (base t true) (row t i) = 0 :=
  (h.left.vertical h.right (h.label i)).eq (Send.zero _) ((chart_table H i).fixed _ _)

lemma Represents.flat (h : Represents φ H t) :
    vertical (base t false) (base t true) (modeAt t 0) = 0 :=
  (h.left.vertical h.right h.complete).eq (Send.zero _) (H.mode.chart.fixed _ _)

lemma Represents.square (h : Represents φ H t) :
    Line.grad (base t false) ⬝ᵥ Line.grad (base t false) =
      row t 0 + Umbilic.speed (base t true)*row t 2 :=
  (h.left.gram h.left).eq ((h.label 0).add ((h.right.gram h.right).mul (h.label 2))) H.X.square

lemma Represents.mixed (h : Represents φ H t) :
    Line.grad (base t false) ⬝ᵥ Line.grad (base t true) =
      row t 1 + Umbilic.speed (base t true)*row t 3 :=
  (h.left.gram h.right).eq ((h.label 1).add ((h.right.gram h.right).mul (h.label 3))) H.X.mixed

end Realize

end Heat.Helmholtz.Rational
