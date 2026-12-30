module

public import Heat.Helmholtz.RealizeRows

@[expose] public section

/-! Undo relabelling and identify every one of the 87 coordinate germs of the resulting patch. -/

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

def record {μ ν : ℝ} (P : Recovery.Cover k A B C μ ν σ o) : Record k :=
  ⟨o,A,B,C,μ,ν,σ,P⟩

def Genuine (k : ChartType) (y : Index → ℝ) (o : Point) (t : Index → germs o) :=
  ∃ A B C, ∃ P : Recovery.Cover k A B C (rate y 0) (rate y 1) (rate y 2) o, (record P).entries = t

lemma Represents.constant (h : Represents φ H t) (hm : Mark t y) (i) :
    Null.const o (rate y i) = rate t i := by
  rw [rate,rate,←hm]
  fin_cases i
  · exact (Send.const (μ:=H.μ) (h (.inl 0))).symm
  · exact (Send.const (μ:=H.ν) (h (.inl 1))).symm
  exact (Send.const (μ:=H.σ) (h (.inl 2))).symm

lemma Represents.genuine (h : Represents φ H t) (hm : Mark t y) (hr : Regular y) :
    Genuine H.k y o t := by
  obtain ⟨A,B,C,P,m⟩ := h.patch hm hr
  obtain ⟨a,b,rfl,rfl⟩ := invert H.k A B
  refine ⟨a,b,C,P,?_⟩
  funext j
  rcases j with i|⟨z,q⟩|⟨i,e⟩|i
  · fin_cases i
    · exact h.constant hm 0
    · exact h.constant hm 1
    exact h.constant hm 2
  · let G := gather (fun _ : Unit => record (k:=H.k) (A:=a) (B:=b) P)
    have hz : component G z () = base t z := by
      cases z
      · exact m.left
      exact m.right
    rcases q with _|i|e
    · exact hz
    · exact (congrArg (fun u => Line.grad u i) hz).trans (h.gradient z i)
    have he := h.hessian z e.1.1 e.1.2
    simp only [second,min_eq_left e.2,max_eq_right e.2] at he
    exact (congrArg (fun u => Line.grad (Line.grad u e.1.2) e.1.1) hz).trans he
  · have he := m.table h i e.1.1.val e.1.2.val e.2
    fin_cases i <;> exact he
  fin_cases i
  · exact m.mode
  · exact (m.profile h 1 0).eq (h (.inr (.inr (.inr 1))))
  · exact (m.profile h 0 1).eq (h (.inr (.inr (.inr 2))))
  exact m.pivot h

end Realize

end Heat.Helmholtz.Rational
