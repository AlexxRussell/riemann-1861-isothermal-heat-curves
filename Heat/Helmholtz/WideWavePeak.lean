module

public import Heat.Helmholtz.WideWaveVolume

@[expose] public section

/-! Encode each varying sixth derivative as a homogeneous polynomial germ. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Ray (packet Path Tensor slice atWord)
open BiWave (Stack stack slot)
open Parametric (SpaceAt Ends slopes eye)
variable {Ω I : Type} [Fintype I] {q : Ω → Point} {x : Ω}
  {s : I → Batch q} {f : Batch q} {c : Stack 5 → I}
  {r : ℤ}

lemma packet_smul (r : ℝ) (T : Tensor n) :
    packet p n (r • T) = r • packet p n T := by
  induction n with
  | zero => simp [packet,Line.scalar]
  | succ n ih =>
    have h (i : Fin 3) : slice (r • T) i = r • slice T i := rfl
    simp only [packet,h,ih,mul_smul_comm,←Finset.smul_sum]
    rw [smul_comm]

def peak (c : Stack 5 → I) (z : Ends I → ℝ) : Tensor 6 :=
  fun w => z (w 0,c (slot (Fin.tail w) le_rfl))

def mode (s : I → Batch q) (x : Ω) (c : Stack 5 → I) :
    SpaceAt s x →ₗ[ℝ] germs (q x) where
  toFun z := packet (q x) 6 (peak c z.val)
  map_add' z w := Ray.packet_add _ (peak c z.val) (peak c w.val)
  map_smul' t z := packet_smul t (peak c z.val)

lemma peaking (he : ∀ j, s (c j) = stack 5 f j) (z : SpaceAt s x) :
    Ray.Top s (slopes s) x z.val f (peak c z.val) := by
  intro w
  have h : Lead (readAt q) s (slopes s) x z.val (d (w 0) (s (c (slot (Fin.tail w) le_rfl))))
      (peak c z.val w) := Lead.variable (w 0,c (slot (Fin.tail w) le_rfl))
  rw [he,stack,slot] at h
  change Lead _ _ _ _ _ (d (w 0) (atWord 5 f (Fin.tail w))) _ at h
  rw [BiWave.atWord_comm] at h
  exact h

lemma low_mode (he : ∀ j, s (c j) = stack 5 f j) (z : SpaceAt s x)
    (hz : mode s x c z ∈ vanish (q x) 6) (i j) :
    z.val (i,c j) = 0 := by
  by_cases hj : j.1.val < 5
  · have hh : Probe (readAt q) s (slopes s) x z.val := z.property
    apply hh.kill _ (Lead.variable (i,c j))
    change Known _ _ (d i (s (c j)))
    rw [he]
    exact BiWave.stack_lower (BiWave.stack_jet he) j hj i
  have hp := Ray.recover (peaking he z) z.property hz
  rcases j with ⟨⟨k,hk⟩,w⟩
  change ¬ k < 5 at hj
  have he' : k = 5 := by omega
  subst k
  have hh := congrFun hp (Fin.cons i w)
  simp only [peak,Fin.cons_zero,Fin.tail_cons,Pi.zero_apply] at hh
  exact hh

end WideWave

end Heat.Helmholtz.Rational
