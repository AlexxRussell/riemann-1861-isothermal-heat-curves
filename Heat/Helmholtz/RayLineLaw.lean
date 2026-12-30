module

public import Heat.Helmholtz.RayTowerLine

@[expose] public section

/-! A finite first-order rational rule for the Cartesian state and the two scalar controls. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

variable {A B : Fin 3 → Batch p} {U V : Fin 3 → germs (p x)}

variable {D : Source p} {w : Slot n → ℝ}

open Heat.Helmholtz.Invertible (Valid)
variable {S : ∀ x, Invertible.Sheet (readVec D.modes x)}

open Conic (RingC pairing direction Isotropic principal_degree adj transported
  restore_smul undo_deg zero_scale)
open Heat.Helmholtz.Invertible (extra sign extra_scale extra_bound Fails chosen)

variable {t : Pattern} {M : ∀ y, LabelsAt (S y) t}

variable {R : Readout}


lemma jet_iterate {i : Fin 3} (r : ℕ) (h : Jet s (n+r) f) :
    Jet s n ((d i)^[r] f) := by
  induction r generalizing f with
  | zero => exact h
  | succ r ih => exact ih (h.lower i)

theorem finite_rule (M : ∀ y, LabelsAt (S y) t) (hs : ∀ x, Valid (S x))
    (hr : ∀ x, Resolves R (readVec D.modes x)) :
    Systematic (extension M) (controls R D 12) R.along := by
  let a := extension M
  let c := controls R D 12
  have hi (j) : Known (readAt p) (couple a c) (extension M j) :=
    Known.coord (s:=couple a c) (.inl j)
  have hc (j) : Known (readAt p) (couple a c) (controls R D 12 j) :=
    Known.coord (s:=couple a c) (.inr j)
  constructor
  · have h := known_controls hs hr hi 1 (by
      intro j hj b
      rw [show j = 0 by omega]
      exact hc b)
    rintro (j|⟨i,b⟩)
    · exact state_known (n:=12) (m:=1) h j
    have he := root_jet (extension_seen M) hs _ (simple M i) (real_root M i) (imag_root M i)
    cases b
    · exact keep_jet hi he.1
    exact keep_jet hi he.2
  have ht (j) : Known (readAt p) (prolong a c R.along) (extension M j) :=
    Known.coord (s:=prolong a c R.along) (.inl (.inl j))
  have h := known_controls hs hr ht 2 (by
    intro j hj b
    interval_cases j
    · exact Known.coord (s:=prolong a c R.along) (.inl (.inr b))
    rw [controls_succ]
    exact Known.coord (s:=prolong a c R.along) (.inr b))
  intro b
  exact jet_iterate (i:=R.along) 12 ((h R.mode).1.lower (if b then R.side else R.along))

end Ray

end Heat.Helmholtz.Rational
