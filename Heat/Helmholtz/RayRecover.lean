module

public import Heat.Helmholtz.RayExtended

@[expose] public section

/-! A finite polynomial realization criterion for marked invertible ordinary charts outside the single-pair case. -/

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


def testExtended (t : Pattern) : Test (Extended t) :=
  fun o T => gate 12 o (T ∘ Sum.inl)

def localExtended (t : Pattern) : Result (Extended t) :=
  fun o y T => Local 12 o (y ∘ Sum.inl) (T ∘ Sum.inl)

theorem recover_extension (M : ∀ y, LabelsAt (S y) t)
    (hs : ∀ x, Valid (S x)) (hk : ∀ x, ¬ Wave.Single (S x))
    (hg : Good (readAt p) (gateAt D)) :
    Checked (extension M) (testExtended t) (localExtended t) := by
  apply checked (closed_extension M hs hk) _ hg
  · intro I s o y φ T h hm he
    have hr : Represents φ D 12 (T ∘ Sum.inl) := fun j => h (.inl j)
    exact hr.local_modes (y:=y ∘ Sum.inl) (fun j => hm (.inl j)) he
  intro I s o φ T h
  exact gate_carries D 12 (φ:=φ) (t:=T ∘ Sum.inl) (fun j => h (.inl j))

structure RegularSeed (t : Pattern) where
  seed : Seed
  sheet : Invertible.Sheet seed.wave
  valid : Valid sheet
  finite : ¬ Wave.Single sheet
  labels : LabelsAt sheet t

def regularSource (t : Pattern) := collect (fun r : RegularSeed t => r.seed)

def chart (t : Pattern) := extension (D:=regularSource t)
  (S:=fun r => r.sheet) (t:=t) (fun r => r.labels)

theorem regular_chart (t : Pattern) :
    Checked (chart t) (testExtended t) (localExtended t) :=
  recover_extension (D:=regularSource t) (S:=fun r => r.sheet) (fun r => r.labels)
    (fun r => r.valid) (fun r => r.finite) (fun r => r.seed.good)

theorem regular_cover (q : Seed) (L : Invertible.Sheet q.wave)
    (hs : Valid L) (hk : ¬ Wave.Single L) : ∃ t, ∃ r : RegularSeed t, r.seed = q := by
  obtain ⟨t,⟨M⟩⟩ := label hs
  exact ⟨t,⟨q,L,hs,hk,M⟩,rfl⟩

end Ray

end Heat.Helmholtz.Rational
