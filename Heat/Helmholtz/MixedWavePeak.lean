module

public import Heat.Helmholtz.MixedWaveJets

@[expose] public section

/-! First variations at the unknown derivative order. -/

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

variable {f g : Batch p} {F G : ℝ}

lemma peak₂ (hf : Jet (state D) 1 f) (hg : Jet (state D) 1 g)
    (h : Face D x v (d i (d j f)) F) (k : Face D x v (d i (d j g)) G) :
    Face D x v (d i (d j (f*g))) (F * readAt p x g + readAt p x f * G) :=
  peak (w:=![j,i]) hf hg h k

lemma peak₃ (hf : Jet (state D) 2 f) (hg : Jet (state D) 2 g)
    (h : Face D x v (d i (d j (d k f))) F) (k' : Face D x v (d i (d j (d k g))) G) :
    Face D x v (d i (d j (d k (f*g)))) (F * readAt p x g + readAt p x f * G) :=
  peak (w:=![k,j,i]) hf hg h k'

lemma drop (hf : Jet (state D) 2 f) (hg : Jet (state D) 1 g)
    (h : Face D x v (d i (d j g)) G) :
    Face D x v (d i (d j (f*g))) (readAt p x f * G) := by
  simpa only [zero_mul,zero_add] using
    peak₂ hf.down hg (((hf.lower j).lower i).base.lead) h

lemma tensor_symm (h : v ∈ Space D x) : (tensor v).Symmetric := by
  have hv : Probe (readAt p) (state D) (augmented (state D) (row D 4)) x v := h
  constructor <;> intro i j k l
  · exact hv.unique (fourth D x v i j k l) (by rw [d_comm];exact fourth D x v j i k l)
  · exact hv.unique (fourth D x v i j k l) (by rw [d_comm j k];exact fourth D x v i k j l)
  exact hv.unique (fourth D x v i j k l) (by rw [d_comm k l];exact fourth D x v i j l k)

lemma tensor_trace (h : v ∈ Space D x) (i j) : ∑ k, tensor v i j k k = 0 := by
  apply Probe.kill h (((knownTrace D).lower j).lower i).base
  rw [lap_sum]
  simp only [d_sum]
  exact Lead.sum fun k => fourth D x v i j k k

end MixedWave

end Heat.Helmholtz.Rational
