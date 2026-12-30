module

public import Heat.Helmholtz.RayMark

@[expose] public section

/-! The selected conic symbol contains every spatial probe after adjoining all marked roots. -/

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


def Complete (s : I → Batch p) (S : ∀ y, Invertible.Sheet (readVec D.modes y)) :=
  ∀ x z, Fails (readVec D.modes x) (direction (some z)) → Marked s S x z

lemma probe_row {q : Conic.Direction} {P : RingC} (hn : 12 ≤ n)
    (h : Seen s n D) (hv : Probe (readAt p) s (unknown D n) x w)
    (hs : Valid (S x)) (hc : Complete s S)
    (hx : Isotropic q) (hz : Fails (readVec D.modes x) q) (hp : P.natDegree + 8 ≤ 2*(n+1)) :
    pairing (n+1) (bump (p x) n w) (P • extra (readVec D.modes x) q) = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
  obtain ⟨z,hz,c,_,hx|hx⟩ := hz.finite hx
  · rw [hx,extra_scale]
    exact zero_scale (marked_test hn h hv hs (hc x z hz) false hp) _
  rw [hx,extra_scale]
  exact zero_scale (marked_test hn h hv hs (hc x z hz) true hp) _

lemma probe_chosen (hn : 12 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w)
    (hs : Valid (S x)) (hc : Complete s S) (a : ℂ) :
    pairing (n+1) (bump (p x) n w) ∈ chosen n a (readVec D.modes x) := by
  have he := conditions (by omega) h hv
  refine ⟨Conic.mem_space.mpr ⟨he,he.reads (by omega),_,layer (by omega) h hv,rfl⟩,?_⟩
  rintro W (hw | ⟨q,hq,hz,rfl⟩) P hp
  · exact (Conic.transport a (fun k _ => principal_degree _ k) he).reads (by omega) W hw P hp
  let k := 2*(n+1)-8
  have h₁ : P.natDegree ≤ k := by unfold k;omega
  have h₂ : 2*(n+1) = k+8 := by unfold k;omega
  rw [transported,LinearMap.comp_apply,h₂,restore_smul a (extra_bound _ q) h₁]
  exact probe_row hn h hv hs hc hq hz ((Nat.add_le_add_right (undo_deg a h₁) _).trans_eq h₂.symm)

lemma without_pair [Finite I] (hn : 12 ≤ n) (h : Seen s n D)
    (hs : ∀ x, Valid (S x)) (hc : Complete s S) (hk : ∀ x, ¬ Wave.Single (S x)) :
    Seen s (n+1) D := by
  refine determine h (fun x w hv => recover_packet hv ?_)
  obtain ⟨a,ha⟩ := Wave.usable (hs x)
  have he := probe_chosen hn h hv (hs x) hc a
  rw [Wave.no_pair (hs x) ha hn (hk x),Submodule.mem_bot] at he
  exact (Conic.pair_kernel (layer (by omega) h hv)).mp he

end Ray

end Heat.Helmholtz.Rational
