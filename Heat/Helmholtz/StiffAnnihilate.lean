module

public import Heat.Helmholtz.StiffLeading

@[expose] public section

/-! Conic moments of the first unknown spatial tensor must annihilate both binary symbols. -/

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


structure Annihilates (D : Bundle p) (x : Ω) (A : germs (p x)) : Prop where
  low : A ∈ vanish (p x) 4
  trace : Line.TraceFree 4 A
  quadratic : ScalarJet.Kills (Conic.form 5 A) 10 4 (P (D.eta x) (D.C x))
  third : ScalarJet.Kills (Conic.form 5 A) 10 6 (R (D.eta x) (D.C x))

lemma pulse_null (r : germs o) (n : ℕ) : pulse r 0 n = 0 := by
  induction n with
  | zero => rw [pulse_zero,map_zero]
  | succ n ih => rw [pulse_succ,ih,mul_zero,mul_zero]

lemma annihilate (h : Visible s D 8) (hv : Probe (readAt p) s u x v)
    (ha : Lead (readAt p) s u x v (D.X 8) α) (hr : Sense s u x v 5 D.r H)
    (hh : H ∈ vanish (p x) 4) (hl : Line.lap H = 0) :
    Annihilates D x (corrected (D.C x) (D.eta x) H) := by
  have hs := energy_equation h hv ha hr hh hl
  rw [eighth h hv ha hr hh hl,signal,pulse_null,mul_zero,sub_zero] at hs
  have ht := corrected_flat (D.C x) (D.eta x) hh
  have he := speed_flat (D.C x) hh
  have hd := corrected_lap (D.C x) (D.eta x) hl
  obtain ⟨hq,hc⟩ := principal hs ht he (speed_lap _ hl) hd
  have hl' : Line.TraceFree 4 (corrected (D.C x) (D.eta x) H) := by
    intro i hi
    rw [hd]
    exact Ideal.mul_mem_left _ _ (Line.restrict he (by omega))
  have hb := ScalarJet.base (Conic.sound ht hl')
  exact ⟨ht,hl',fun _ hp => hb.next.kill hq _ (by omega),
    fun _ hp => hb.next.next.kill hc _ (by omega)⟩

lemma Annihilates.sound (h : Annihilates D x A) : Conic.Sound 5 A :=
  Conic.sound h.low h.trace

lemma Annihilates.ordinary (h : Annihilates D x A)
    (ha : ScalarJet.Ordinary (D.eta x) (D.C x)) : A ∈ vanish (p x) 5 := by
  apply Conic.recover h.trace h.low
  intro i hi
  rw [←Conic.form_X]
  exact ScalarJet.apart_kills (by decide) (by decide) (ScalarJet.P_degree _ _)
    (ScalarJet.R_degree _ _) (by decide) ha h.quadratic h.third _ (by simpa using hi)

end Stiff

end Heat.Helmholtz.Rational
