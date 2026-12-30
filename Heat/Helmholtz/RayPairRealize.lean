module

public import Heat.Helmholtz.RayQuasiCheck

@[expose] public section

/-! The unique balanced pair has an exact line-table realization with two controls and genuine Helmholtz triples on balls. -/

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


def enter {K : Type} (j : K) : Aux K := .inl (.inl (.inl j))

def pairTest (t : Pattern) : Test (Aux (Extended t)) :=
  fun o T => testExtended t o (T ∘ enter)

def pairLocal (t : Pattern) : Result (Aux (Extended t)) :=
  fun o y T => localExtended t o (y ∘ enter) (T ∘ enter)

variable {L : Rule (Extended t)}

theorem pair_test (h : Records L (pairState t R) (pairControls t R) R.along) :
    CheckedLine h.quasi (pairTest t) (pairLocal t) := by
  have hg : Good (readAt (fun y : PairSeed t R => y.seed.center)) (gateAt (pairSource t R)) :=
    fun y => y.seed.good
  apply h.quasi.checked _ hg
  · intro I s o y φ T h hm he
    have hr : Represents φ (pairSource t R) 12 (T ∘ enter ∘ Sum.inl) :=
      fun j => h (enter (.inl j))
    exact hr.local_modes (y:=y ∘ enter ∘ Sum.inl) (fun j => hm (enter (.inl j))) he
  intro I s o φ T h
  exact gate_carries (pairSource t R) 12 (φ:=φ) (t:=T ∘ enter ∘ Sum.inl)
    (fun j => h (enter (.inl j)))

theorem pair_realization (t : Pattern) (R : Readout) :
    ∃ L, ∃ h : Records L (pairState t R) (pairControls t R) R.along,
      CheckedLine h.quasi (pairTest t) (pairLocal t) := by
  obtain ⟨L,h⟩ := (pair_rule t R).records
  exact ⟨L,h,pair_test h⟩

end Ray

end Heat.Helmholtz.Rational
