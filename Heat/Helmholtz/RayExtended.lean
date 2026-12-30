module

public import Heat.Helmholtz.RayList
public import Heat.Helmholtz.RayInclude

@[expose] public section

/-! Augment the Cartesian state by the real and imaginary root values, with at most twelve new real entries. -/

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


abbrev Extended (t : Pattern) := Coordinate 12 ⊕ (Fin t.1.val × Bool)

def roots (M : ∀ y, LabelsAt (S y) t) (i : Fin t.1.val) : ComplexBatch p :=
  fun y => (M y).root i

def extension (M : ∀ y, LabelsAt (S y) t) : Extended t → Batch p :=
  Sum.elim (state D 12) (fun j => if j.2 then im (roots M j.1) else re (roots M j.1))

lemma extension_seen (M : ∀ y, LabelsAt (S y) t) : Seen (extension M) 12 D :=
  keep_seen (fun i => Known.coord (s:=extension M) (.inl i)) (seen D 12)

lemma real_root (M : ∀ y, LabelsAt (S y) t) (i : Fin t.1.val) :
    Known (readAt p) (extension M) (re (roots M i)) :=
  Known.coord (s:=extension M) (.inr (i,false))

lemma imag_root (M : ∀ y, LabelsAt (S y) t) (i : Fin t.1.val) :
    Known (readAt p) (extension M) (im (roots M i)) :=
  Known.coord (s:=extension M) (.inr (i,true))

lemma factor_apply (P : Family p) (i : Fin 3) (y : Ω) :
    select i P y = factor i (P y) := by fin_cases i <;> rfl

lemma simple (M : ∀ y, LabelsAt (S y) t) (i : Fin t.1.val) :
    Simple (select (t.2 i) (curve (slope S) (incline S))) (roots M i) := by
  constructor
  · funext y
    rw [valueC,factor_apply]
    exact ((M y).mark i).2.1
  intro y
  rw [valueC,formal,factor_apply]
  exact ((M y).mark i).2.2

lemma complete_marks (M : ∀ y, LabelsAt (S y) t) : Complete (extension M) S := by
  intro x z hz
  obtain ⟨i,hi⟩ := (M x).covers z hz
  exact ⟨roots M i,t.2 i,hi,fun y => ((M y).mark i).1,simple M i,real_root M i,imag_root M i⟩

theorem closed_extension (M : ∀ y, LabelsAt (S y) t)
    (hs : ∀ x, Valid (S x)) (hk : ∀ x, ¬ Wave.Single (S x)) : Closed (extension M) := by
  have h := extension_seen M
  rintro (j|⟨i,b⟩)
  · exact state_known (n:=12) (m:=1) (without_pair le_rfl h hs (complete_marks M) hk) j
  have he := root_jet h hs _ (simple M i) (real_root M i) (imag_root M i)
  cases b
  · exact he.1
  exact he.2

end Ray

end Heat.Helmholtz.Rational
