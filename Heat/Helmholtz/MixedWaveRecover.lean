module

public import Heat.Helmholtz.MixedWavePair

@[expose] public section

/-! The pulled-back profile and fourth tensor determine every formal variation. -/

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

lemma recoverR (w : Stack 3) (h : ¬ w.1.val < 3) :
    ∃ j k l, spatial w = idx j k l := by
  rcases w with ⟨⟨n,hn⟩,w⟩
  change ¬ n < 3 at h
  have he : n = 3 := by omega
  subst n
  have hh : w = ![w 0,w 1,w 2] := funext fun j => by fin_cases j <;> rfl
  exact ⟨w 2,w 1,w 0,congrArg (fun t => spatial (slot t le_rfl)) hh⟩

lemma recoverB (w : Stack 2) (h : ¬ w.1.val < 2) :
    ∃ j k, right w = idxB j k := by
  rcases w with ⟨⟨n,hn⟩,w⟩
  change ¬ n < 2 at h
  have he : n = 2 := by omega
  subst n
  have hh : w = ![w 0,w 1] := funext fun j => by fin_cases j <;> rfl
  exact ⟨w 1,w 0,congrArg (fun t => right (slot t le_rfl)) hh⟩

lemma recoverW (h : v ∈ Space D x) (hu : top v = 0) (i : Axis) (w : Rows) :
    v (.inl (i,value w)) = 0 := by
  rcases w with ⟨n,a⟩
  by_cases hn : n = 3
  · subst n
    rw [row_top h,hu]
    simp [one,lower]
  have hk := knownRow D (m:=1) (n:=n.val) (by decide) (by omega) a
  exact Probe.kill h (hk.lower i).base
    (Lead.variable (u:=augmented (state D) (row D 4)) (.inl (i,value ⟨n,a⟩)))

lemma determined (h : v ∈ Space D x) (hr : Regular D x) (hu : top v = 0)
    (hz : ∀ i j k l, tensor v i j k l = 0) : v = 0 := by
  have hzero (i a) (ha : Known (readAt p) (state D) (d i (state D a))) :
      v (.inl (i,a)) = 0 := Probe.kill h ha
        (Lead.variable (u:=augmented (state D) (row D 4)) (.inl (i,a)))
  funext e
  rcases e with ⟨i,w⟩|a
  · rcases w with j|w|w|w
    · exact hzero _ _ ((knownLabel _ _ 1).lower i).base
    · by_cases hw : w.1.val < 3
      · exact hzero _ _ (stack_lower (knownR D) w hw i)
      obtain ⟨j,k,l,he⟩ := recoverR w hw
      change v (.inl (i,spatial w)) = 0
      rw [he]
      exact hz _ _ _ _
    · by_cases hw : w.1.val < 2
      · exact hzero _ _ (stack_lower (knownB D) w hw i)
      obtain ⟨j,k,he⟩ := recoverB w hw
      change v (.inl (i,right w)) = 0
      rw [he]
      exact cube_zero h hr hz _ _ _
    exact recoverW h hu _ _
  exact congrFun hu a

end MixedWave

end Heat.Helmholtz.Rational
