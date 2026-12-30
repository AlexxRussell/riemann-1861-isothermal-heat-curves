module

public import Heat.Helmholtz.RayAxis

@[expose] public section

/-! Projecting a formal probe onto the two-dimensional symbol identifies its homogeneous variation mode by mode. -/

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

open Conic (Direction)
variable {o : Point} {H : Fin 3 → germs o} {T : Invertible.Sheet H} {q V : Direction}


lemma wave_close (hn : 12 ≤ n) (hs : Valid T)
    (hq : Isotropic q) (hv : V ≠ 0) (hk : Wave.SymbolKernel H q V)
    {U : Fin 3 → germs o} (hu : Line.Layer n U)
    (ha : ∀ a, pairing (n+1) U ∈ chosen n a H) :
    ∃ c : ℂ, ∀ i, U i - Wave.model o q (n+1) (c * V i) ∈ vanish o (n+1) := by
  obtain ⟨a,he⟩ := Wave.usable hs
  obtain ⟨c,hc⟩ := (Wave.exact_two hs he hn hq hv hk).2.2.surjective ⟨_,ha a⟩
  let W := Wave.packet o q (n+1) (c • V)
  have hw : Line.Layer n (U-W) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using Conic.layer_add hu
      (Conic.layer_smul (Wave.packet_layer o hq n (c • V)) (-1))
  have hp : Conic.project o (n+1) W = Conic.project o (n+1) U := congrArg Subtype.val hc
  refine ⟨c,(Conic.pair_kernel hw).mp ?_⟩
  rw [←Conic.project_apply,map_sub,hp,sub_self]

lemma wave_sense (hn : 12 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w)
    (hs : Valid (S x)) (hc : Complete s S)
    (hq : Isotropic q) (hV : V ≠ 0) (hk : Wave.SymbolKernel (readVec D.modes x) q V) :
    ∃ c : ℂ, ∀ i, Sense s (unknown D n) x w (n+1) (D.modes i)
      (Wave.model (p x) q (n+1) (c * V i)) := by
  obtain ⟨c,he⟩ := wave_close hn hs hq hV hk (layer (by omega) h hv)
    (probe_chosen hn h hv hs hc)
  exact ⟨c,fun i => (graded_packet (by omega) h hv 0 i).now.change (he i)⟩

end Ray

end Heat.Helmholtz.Rational
