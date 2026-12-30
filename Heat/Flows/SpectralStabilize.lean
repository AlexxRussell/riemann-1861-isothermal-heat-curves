module

public import Heat.Flows.SpectralClosed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
open scoped Topology
variable {p : Labels} {U : Set Labels} {t : ℝ}

variable {K : Pick} {R : Rows} {i : Fin 4} {k : ℕ}

open Bivariate Heat.Helmholtz.Fiber.Order Reduced.Flat


theorem Best.stable_span (h : Best R U K) (ho : IsOpen U) (hp : p ∈ U)
    (hr : ClosedAt R p) (g : Gap K k) (hn : (table t (pack K (R p))).det ≠ 0) :
    ∀ w, read t (R p w) ∈ part (table t (pack K (R p))) (rowsBelow K k) := by
  obtain ⟨G,T,v,hg,hv⟩ := hr t
  have hd := displays (K := K) hg
  have hz (w : Words) (hw : w.length ≤ k) (j) (hj : j ∉ rowsBelow K k) :
      ((matrix K G).updateRow j (G w)).det = 0 := by
    have hl : (Slot.word w).fee < (K j).fee := (Nat.mul_le_mul_left _ hw).trans_lt (g.high hj)
    apply (hd.update j (hg w)).zero
    filter_upwards [ho.eventually_mem hp] with q hq
    exact h.replace (i := j) hq t (Slot.word w) hl
  have he (i) (hi : i ∈ rowsBelow K k) (b) (j) (hj : j ∉ rowsBelow K k) :
      ((matrix K G).updateRow j (cov (v b) (T b) (matrix K G i))).det = 0 := by
    obtain ⟨w,hw,hl⟩ := g.short hi
    have hm : matrix K G i = G w := by
      change (K i).germ G = _
      rw [hw];rfl
    rw [hm,← hv]
    exact hz (b :: w) hl j hj
  intro w
  have hs := specialize (stable_all (I := rowsBelow K k) (A := matrix K G) G T v hv (hd.unit hn) (hz [] (Nat.zero_le _)) he w)
  rwa [(hg w).eval,hd.eval] at hs

lemma Best.no_jump (h : Best R U K) (ho : IsOpen U) (hp : p ∈ U)
    (hr : ClosedAt R p) (hn : (table t (pack K (R p))).det ≠ 0)
    (g : Gap K k) {w : Words} (hw : K i = Slot.word w) : w.length < k := by
  by_contra! hh
  have hi : i ∉ rowsBelow K k := by
    change ¬ (K i).fee < 2*k
    rw [hw,Slot.fee]
    omega
  have hm : table t (pack K (R p)) i = read t (R p w) := by rw [table_pack,hw];rfl
  have hs := h.stable_span ho hp hr g hn w
  rw [← hm] at hs
  have hx := replace_zero (B := table t (pack K (R p))) hs (fun _ _ => rfl) hi
  rw [updateRow_eq_self] at hx
  contradiction

end Spectral
end Heat.Flows
