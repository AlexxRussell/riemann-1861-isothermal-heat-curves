module

public import Heat.Helmholtz.RayAxisMaps

@[expose] public section

/-! A finite set of coordinate choices covers every ordinary seed with one persistent balanced pair. -/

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


instance : Finite Readout := Finite.of_injective
  (fun R : Readout => (R.along,R.side,R.mode)) (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ he
    simpa using he)

structure PairSeed (t : Pattern) (R : Readout) where
  seed : Seed
  sheet : Invertible.Sheet seed.wave
  valid : Valid sheet
  labels : LabelsAt sheet t
  axis : Resolves R seed.wave

def pairSource (t : Pattern) (R : Readout) := collect (fun r : PairSeed t R => r.seed)

def naming (t : Pattern) (R : Readout) :
    ∀ y : PairSeed t R, LabelsAt (H:=readVec (pairSource t R).modes y) y.sheet t :=
  fun y => y.labels

def pairState (t : Pattern) (R : Readout) := extension (D:=pairSource t R)
  (S:=fun r => r.sheet) (t:=t) (naming t R)

def pairControls (t : Pattern) (R : Readout) := controls R (pairSource t R) 12

theorem pair_cover (q : Seed) (L : Invertible.Sheet q.wave)
    (hs : Valid L) (hk : Wave.Single L) : ∃ t R, ∃ r : PairSeed t R, r.seed = q := by
  obtain ⟨t,⟨M⟩⟩ := label hs
  obtain ⟨R,hR⟩ := readout hs hk
  exact ⟨t,R,⟨q,L,hs,M,hR⟩,rfl⟩

theorem pair_rule (t : Pattern) (R : Readout) :
    Systematic (pairState t R) (pairControls t R) R.along :=
  finite_rule (D:=pairSource t R) (S:=fun r => r.sheet) (naming t R)
    (fun r => r.valid) (fun r => r.axis)

theorem pair_recursion (t : Pattern) (R : Readout) (k : ℕ) :
    Seen (prefixState (D:=pairSource t R) (S:=fun r => r.sheet) (naming t R) R k)
      (12+k) (pairSource t R) :=
  line_rule (D:=pairSource t R) (S:=fun r => r.sheet) (naming t R)
    (fun r => r.valid) (fun r => r.axis) k

end Ray

end Heat.Helmholtz.Rational
