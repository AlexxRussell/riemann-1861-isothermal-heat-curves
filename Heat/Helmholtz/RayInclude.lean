module

public import Heat.Helmholtz.RayChosen

@[expose] public section

/-! Rational jet control persists when new coordinates are adjoined to a state. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}


variable {L : Type*} {t : L → Batch p} {D : Source p}

lemma keep_known (hi : ∀ i, Known (readAt p) t (s i)) (h : Known (readAt p) s f) :
    Known (readAt p) t f := by
  have polynomial (q : Poly I) : Known (readAt p) t (applyAt s q) := by
    induction q using MvPolynomial.induction_on with
    | C j =>
      rw [applyAt_C,←applyAt_C t j]
      exact .poly _
    | add f g h k => rw [map_add];exact h.add k
    | mul_X f i h => rw [map_mul,applyAt_X];exact h.mul (hi i)
  obtain ⟨a,b,ha,hb⟩ := h
  exact (polynomial a).cancel ha (hb.symm ▸ polynomial b)

lemma keep_jet (hi : ∀ i, Known (readAt p) t (s i)) (h : Jet s n f) : Jet t n f := by
  induction n generalizing f with
  | zero => exact keep_known hi h.base
  | succ n ih => exact Jet.up (keep_known hi h.base) fun i => ih (h.lower i)

lemma keep_seen (hi : ∀ i, Known (readAt p) t (s i)) (h : Seen s n D) : Seen t n D :=
  fun i => ⟨keep_jet hi (h i).1,keep_known hi (h i).2⟩

lemma probe_zero : Probe (readAt p) s u x 0 := by
  intro a _
  simp [form]

lemma root_jet {S : ∀ y, Invertible.Sheet (readVec D.modes y)}
    {Y : ComplexBatch p} (h : Seen s 12 D) (hs : ∀ x, Invertible.Valid (S x))
    (i : Fin 3) (he : Simple (select i (curve (slope S) (incline S))) Y)
    (hr : Known (readAt p) s (re Y)) (hi : Known (readAt p) s (im Y)) :
    Jet s 1 (re Y) ∧ Jet s 1 (im Y) := by
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    rw [show re Y = 0 from Subsingleton.elim _ _,show im Y = 0 from Subsingleton.elim _ _]
    exact ⟨Jet.zero,Jet.zero⟩
  | inr hΩ =>
    obtain ⟨x⟩ := hΩ
    obtain ⟨hl,hk⟩ := stationary le_rfl h probe_zero (hs x)
    have hy := simple_stationary (n:=8) hl hk i he hr hi
    exact ⟨hy.real.same.jet.le (by decide),hy.imag.same.jet.le (by decide)⟩

end Ray

end Heat.Helmholtz.Rational
