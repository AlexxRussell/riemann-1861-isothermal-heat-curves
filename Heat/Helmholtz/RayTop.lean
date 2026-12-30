module

public import Heat.Helmholtz.RayTensor

@[expose] public section

/-! Commutation of directional derivatives makes each admissible top array symmetric. This gives the expected Taylor derivative recurrence. -/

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

variable {V : Tensor n}

def Top (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (f : Batch p) (V : Tensor n) := ∀ w, Lead (readAt p) s u x v (atWord n f w) (V w)

lemma Top.slice {V : Tensor (n+1)} (h : Top s u x v f V) (i : Fin 3) :
    Top s u x v (d i f) (Ray.slice V i) := by
  intro w
  simpa only [atWord_cons,Ray.slice] using h (Fin.cons i w)

lemma Top.unique {W : Tensor n} (h : Top s u x v f V) (k : Top s u x v f W)
    (hv : Probe (readAt p) s u x v) : V = W := funext fun w => hv.unique (h w) (k w)

lemma Top.symmetric {V : Tensor (n+2)} (h : Top s u x v f V) (hv : Probe (readAt p) s u x v)
    (i j : Fin 3) : Ray.slice (Ray.slice V i) j = Ray.slice (Ray.slice V j) i := by
  have h₁ := (h.slice i).slice j
  rw [d_comm] at h₁
  exact h₁.unique ((h.slice j).slice i) hv

lemma packet_diff {V : Tensor (n+1)} (h : Top s u x v f V) (hv : Probe (readAt p) s u x v)
    (j : Fin 3) :
    diff (axis j) (packet (p x) (n+1) V) = packet (p x) n (slice V j) := by
  induction n generalizing f with
  | zero => simp [packet,diff_sum,diff_mul,delta_diff,Null.diff_const]
  | succ n ih =>
    rw [packet,smul_diff,diff_sum]
    have ht (i) := ih (h.slice i)
    have hc (i) : slice (slice V i) j = slice (slice V j) i := h.symmetric hv _ _
    simp only [diff_mul,delta_diff,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,ht,hc]
    have hx (x : germs (p x)) : x + ((n:ℝ)+1) • x = ((n:ℝ)+1+1) • x := by
      rw [add_smul ((n:ℝ)+1) (1:ℝ),one_smul,add_comm]
    rw [assemble,hx,smul_smul,Nat.cast_succ,inv_mul_cancel₀ (by positivity),one_smul]

end Ray

end Heat.Helmholtz.Rational
