module

public import Heat.Helmholtz.RayControl

@[expose] public section

/-! The two order-thirteen readings and their repeated derivatives along one Cartesian line determine every higher mixed jet rationally. -/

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


def prefixState (M : ∀ y, LabelsAt (S y) t) (R : Readout) (k : ℕ) :
    (Extended t ⊕ (Fin k × Bool)) → Batch p :=
  Sum.elim (extension M) (fun j => controls R D (12+j.1.val) j.2)

lemma known_controls [Finite I] (hs : ∀ x, Valid (S x))
    (hr : ∀ x, Resolves R (readVec D.modes x))
    (hi : ∀ j, Known (readAt p) s (extension M j)) (k : ℕ)
    (hk : ∀ j < k, ∀ b, Known (readAt p) s (controls R D (12+j) b)) :
    Seen s (12+k) D := by
  induction k with
  | zero => exact keep_seen hi (extension_seen M)
  | succ k ih =>
    have hc : Complete s S := by
      intro x z hz
      obtain ⟨i,he⟩ := (M x).covers z hz
      exact ⟨roots M i,t.2 i,he,fun y => ((M y).mark i).1,simple M i,
        keep_known hi (real_root M i),keep_known hi (imag_root M i)⟩
    exact with_controls (n:=12+k) (Nat.le_add_right _ _) (ih (fun j hj => hk j (by omega))) hs hc hr
      (hk k (Nat.lt_succ_self k))

theorem line_rule (M : ∀ y, LabelsAt (S y) t) (hs : ∀ x, Valid (S x))
    (hr : ∀ x, Resolves R (readVec D.modes x)) (k : ℕ) :
    Seen (prefixState M R k) (12+k) D := by
  have hi (j) : Known (readAt p) (prefixState M R k) (extension M j) :=
    Known.coord (s:=prefixState M R k) (.inl j)
  exact known_controls hs hr hi k fun j hj b => Known.coord (s:=prefixState M R k)
    (.inr (⟨j,hj⟩,b))

abbrev Plane (K : Type) := K ⊕ Bool
abbrev Slab (K : Type) := Plane K ⊕ Bool

def couple {K : Type} (a : K → Batch p) (c : Bool → Batch p) :
    Plane K → Batch p := Sum.elim a c

def prolong {K : Type} (a : K → Batch p) (c : Bool → Batch p) (l : Fin 3) :
    Slab K → Batch p := Sum.elim (couple a c) (fun b => d l (c b))

structure Systematic {K : Type} (a : K → Batch p) (c : Bool → Batch p) (l : Fin 3) : Prop where
  state : ∀ j, Jet (couple a c) 1 (a j)
  control : ∀ b, Jet (prolong a c l) 1 (c b)

end Ray

end Heat.Helmholtz.Rational
