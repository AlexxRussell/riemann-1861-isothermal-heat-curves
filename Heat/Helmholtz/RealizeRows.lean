module

public import Heat.Helmholtz.RealizePull

@[expose] public section

/-! Transfer the full label tables for the intercept, direction and completing profile. -/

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

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

variable {X : ℕ → ℕ → Batch p} {Y : Recovery.Rows o}

variable {σ : ℝ} {P : Recovery.Patch M A B C σ o}

lemma tracks (P : Recovery.Patch M A B C σ o) (i) :
    Recovery.Tracks P.model.a P.model.b (rows P.model i) := by
  fin_cases i
  · exact P.system.trackC
  · exact P.system.trackD
  · exact P.system.trackU
  exact P.system.trackV

lemma Matches.sendLeft (m : Matches P t) (h : Represents φ H t) :
    Send φ H.X.a P.model.a := m.left.symm ▸ h.left

lemma Matches.sendRight (m : Matches P t) (h : Represents φ H t) :
    Send φ H.X.b P.model.b := m.right.symm ▸ h.right

lemma Matches.row (m : Matches P t) (h : Represents φ H t) (i) :
    Send φ (tables H i 0 0) (rows P.model i 0 0) := by rw [m.label];exact h.label _

lemma Matches.profile (m : Matches P t) (h : Represents φ H t) (i j) :
    Cleared φ (H.F i j) (Recovery.table P.ordinary.submersion P.analytic i j) :=
  follow (m.sendLeft h) (m.sendRight h) (Recovery.regular P.ordinary.toNormalizedLine) H.mode.chart
    (Recovery.table_tracks P.ordinary.submersion P.analytic) (by rw [m.mode];exact h.complete) i j

lemma Matches.table (m : Matches P t) (h : Represents φ H t) (i) (l r : ℕ) (hl : l+r ≤ 4) :
    rows P.model i l r = entry t i l r hl :=
  (follow (m.sendLeft h) (m.sendRight h) (Recovery.regular P.ordinary.toNormalizedLine)
    (chart_table H i) (tracks P i) (m.row h i) l r).eq (h.table i l r hl)

lemma Matches.pivot (m : Matches P t) (h : Represents φ H t) :
    let Q := Recovery.table P.ordinary.submersion P.analytic
    2*P.model.D 0 0*Q 2 0 - P.model.C 0 0*Q 1 1 = modeAt t 3 := by
  have h₂ : Send φ 2 2 := by rw [←one_add_one_eq_two,←one_add_one_eq_two];exact (Send.one _).add (Send.one _)
  exact ((((h₂.mul (m.row h 1)).cleared.mul (m.profile h 2 0)).sub
    ((m.row h 0).cleared.mul (m.profile h 1 1))).eq (h (.inr (.inr (.inr 3)))))

end Realize

end Heat.Helmholtz.Rational
