module

public import Heat.Helmholtz.RealizeIdentity

@[expose] public section

/-! The ordered eigenvalues are part of the marked data. The shear orientation gives the same fixed linear drift equations after realization. -/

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

lemma Send.rate {μ : Ω → ℝ} {r : ℝ}
    (h : Send φ (Rational.const p μ) a) (he : evaluate o a = r) :
    Send φ (Rational.const p μ) (Null.const o r) := by
  rw [←he,←h.const]
  exact h

lemma Represents.law (h : Represents φ H t) (hm : Mark t y) :
    let L := H.k.law (rate y 0) (rate y 1)
    Send φ (const p (fun x => (H.X.law x).aa)) (Null.const o L.aa) ∧
    Send φ (const p (fun x => (H.X.law x).ab)) (Null.const o L.ab) ∧
    Send φ (const p (fun x => (H.X.law x).ba)) (Null.const o L.ba) ∧
    Send φ (const p (fun x => (H.X.law x).bb)) (Null.const o L.bb) := by
  have hμ : Send φ (const p H.μ) (Null.const o (rate y 0)) :=
    Send.rate (μ:=H.μ) (h (.inl 0)) (hm _)
  have hν : Send φ (const p H.ν) (Null.const o (rate y 1)) :=
    Send.rate (μ:=H.ν) (h (.inl 1)) (hm _)
  have hz : Send φ (const p (fun _ => 0)) (Null.const o 0) := by
    rw [show const p (fun _ => 0) = 0 from funext fun x => map_zero _,map_zero]
    exact Send.zero _
  have hd : Send φ (const p (fun x => H.μ x-H.ν x))
      (Null.const o (rate y 0-rate y 1)) := by
    rw [show const p (fun x => H.μ x-H.ν x) = const p H.μ-const p H.ν from
      funext fun x => map_sub (Null.const (p x)) _ _,map_sub]
    exact hμ.sub hν
  simp only [H.law]
  cases H.k
  · exact ⟨hμ,hz,hz,hν⟩
  · exact ⟨hν,hz,hz,hμ⟩
  exact ⟨hμ,hz,hd,hν⟩

lemma Represents.wave (h : Represents φ H t) (hm : Mark t y) :
    Line.lap (modeAt t 0) = Null.const o (rate y 2)*modeAt t 0 :=
  h.complete.lap.eq ((Send.rate (μ:=H.σ) (h (.inl 2)) (hm _)).mul h.complete) H.mode.eigen

lemma Represents.pair (h : Represents φ H t) (hm : Mark t y) :
    let L := H.k.law (rate y 0) (rate y 1)
    Line.lap (base t false) = Null.const o L.aa*base t false+Null.const o L.ab*base t true ∧
    Line.lap (base t true) = Null.const o L.ba*base t false+Null.const o L.bb*base t true := by
  obtain ⟨haa,hab,hba,hbb⟩ := h.law hm
  exact ⟨h.left.lap.eq ((haa.mul h.left).add (hab.mul h.right)) H.X.left,
    h.right.lap.eq ((hba.mul h.left).add (hbb.mul h.right)) H.X.right⟩

end Realize

end Heat.Helmholtz.Rational
