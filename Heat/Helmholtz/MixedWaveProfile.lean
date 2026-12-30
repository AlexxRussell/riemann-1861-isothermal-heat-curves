module

public import Heat.Helmholtz.MixedWavePeak

@[expose] public section

/-! The profile contributes exactly its fourth derivatives pulled back under the two modes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

open BiWave (Stack stack slot stack_jet stack_lower normal peak)
open Parametric (Extended augmented SpacePlus sensor AvailablePlus)
open Module (finrank)
variable {Ω : Type} {p : Ω → Point} {x : Ω}

variable {D : Bundle p} {v : Extended Slot (Fin 5) → ℝ}

lemma profile₁ (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i) (a : Fin 4) :
    Face D x v (d i (row D 3 a))
      (one (BiWave.normal D.R x) (BiWave.normal D.B x) (top v) i a) := by
  rw [row_succ]
  exact ((top_lead D x v a.succ).right ((knownR D).lower i).base).add
    ((top_lead D x v a.castSucc).right ((knownB D).lower i).base)

lemma profile₂ (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j) (a : Fin 3) :
    Face D x v (d i (d j (row D 2 a)))
      (two (BiWave.normal D.R x) (BiWave.normal D.B x) (top v) i j a) := by
  rw [row_succ,d_add,d_mul,d_mul]
  have hf (a : Fin 4) : Known (readAt p) (state D) (row D 3 a) :=
    (knownRow D (m:=0) (n:=3) (by decide) (by decide) a).base
  have h₁ := ((profile₁ D x v i a.succ).right ((knownR D).lower j).base).add
    (((hf a.succ).mul (((knownR D).lower j).lower i).base).lead)
  have h₂ := ((profile₁ D x v i a.castSucc).right ((knownB D).lower j).base).add
    (((hf a.castSucc).mul (((knownB D).lower j).lower i).base).lead)
  simpa only [add_zero] using! h₁.add h₂

lemma profile₃ (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j k) :
    Face D x v (d i (d j (d k (gram D.R D.R))))
      (readAt p x (D.W 0 1) * cube v i j k) := by
  rw [D.speed,D.chart,d_add,d_add]
  have ha := knownPart D 1 0 (m:=2) (by decide) (by decide)
  have hb := knownPart D 0 1 (m:=2) (by decide) (by decide)
  have h₀ := (((ha.mul ((knownR D).lower k)).lower j).lower i).base
  have h₁ := drop hb ((knownB D).lower k) (third D x v i j k)
  simpa only [zero_add] using h₀.lead.add h₁

lemma speed (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j k) :
    Face D x v (d i (d j (d k (gram D.R D.R))))
      (2 * (BiWave.normal D.R x ⬝ᵥ tensor v i j k)) := by
  simp only [gram,vector,dotProduct,d_sum,BiWave.normal,Finset.mul_sum]
  apply Lead.sum
  intro l
  convert peak₃ ((knownR D).lower l) ((knownR D).lower l)
    (fourth D x v i j k l) (fourth D x v i j k l) using 1
  ring

lemma coupled (h : v ∈ Space D x) (i j k) :
    readAt p x (D.W 0 1) * cube v i j k = 2 * (BiWave.normal D.R x ⬝ᵥ tensor v i j k) :=
  Probe.unique h (profile₃ D x v i j k) (speed D x v i j k)

end MixedWave

end Heat.Helmholtz.Rational
