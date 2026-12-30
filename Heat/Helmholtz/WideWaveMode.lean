module

public import Heat.Helmholtz.WideWavePeak

@[expose] public section

/-! Both harmonic packets obey the graded variation law. Vanishing along a line annihilates each packet on its quadratic ideal. -/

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

structure Mode (s : I → Batch q) (c : Stack 5 → I) (f : Batch q) (μ : Ω → ℝ) : Prop where
  state : ∀ j, s (c j) = stack 5 f j
  eigen : lap f = const q μ * f
  rate : Known (readAt q) s (const q μ)

variable {μ : Ω → ℝ}

lemma Mode.packet (h : Mode s c f μ) (z : SpaceAt s x) :
    Watch s (slopes s) x z.val 6 f (mode s x c z) :=
  Ray.response (peaking h.state z) z.property (BiWave.stack_jet h.state) h.eigen h.rate 1

lemma Mode.harmonic (h : Mode s c f μ) (z : SpaceAt s x) : Line.lap (mode s x c z) = 0 := by
  apply Ray.harmonic (peaking h.state z) z.property
  rw [h.eigen]
  exact (Jet.fixed h.rate (d_const _ _) 4).mul (BiWave.stack_jet h.state).down

lemma Mode.sound (h : Mode s c f μ) (z : SpaceAt s x) : Conic.Sound 6 (mode s x c z) := by
  refine Conic.sound (Ray.packet_vanish (peaking h.state z) z.property
    (BiWave.stack_jet h.state)) ?_
  intro i _
  rw [h.harmonic]
  exact (vanish _ _).zero_mem

lemma Mode.eye (h : Mode s c f μ) (z : SpaceAt s x) (he : ∀ i, eye r I i z.val = 0) :
    Line.grad (mode s x c z) 0 + (r:ℝ) • Line.grad (mode s x c z) 1 = 0 := by
  have hz : slice (peak c z.val) 0 + (r:ℝ) • slice (peak c z.val) 1 = 0 := by
    funext w
    simpa only [slice,peak,Fin.cons_zero,Fin.tail_cons,Pi.add_apply,Pi.smul_apply,
      Parametric.eye,LinearMap.add_apply,LinearMap.proj_apply,LinearMap.smul_apply,
      Pi.zero_apply] using he (c (slot w le_rfl))
  have hp (i) : Line.grad (mode s x c z) i = Ray.packet (q x) 5 (slice (peak c z.val) i) :=
    Ray.packet_diff (peaking h.state z) z.property i
  rw [hp,hp,←packet_smul,←Ray.packet_add,hz,Ray.packet_zero]

lemma Mode.kills (h : Mode s c f μ) (z : SpaceAt s x)
    (he : ∀ i, Parametric.eye r I i z.val = 0) :
    Kills (tilt r) (Conic.form 6 (mode s x c z)) := by
  intro P hp
  have ht := (h.sound z 5 (by decide)).2
  have hz := h.eye z he
  have hf := Conic.form_zero (show Line.grad (mode s x c z) 0 +
      (r:ℝ) • Line.grad (mode s x c z) 1 ∈ vanish (q x) 5 by
    rw [hz]; exact (vanish _ _).zero_mem) P
  rw [Conic.form_add,Conic.form_smul,Complex.real_smul] at hf
  rw [tilt,mul_add,map_add,mul_left_comm P (C _),Conic.form_C,
    Conic.symbol ht _ hp,Conic.symbol ht _ hp]
  exact hf

end WideWave

end Heat.Helmholtz.Rational
