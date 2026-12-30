module

public import Heat.Helmholtz.RayLeibniz

@[expose] public section

/-! Eigenmode traces are known already at the preceding order. The top homogeneous displacement is harmonic. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

variable {μ : Ω → ℝ}

lemma lap_fixed (μ : Ω → ℝ) (f : Batch p) :
    lap (const p μ * f) = const p μ * lap f := by
  simp only [lap_sum,d_mul,d_const,zero_mul,zero_add,Finset.mul_sum]

lemma lift_eigen (hf : Jet s n f) (hl : lap f = const p μ * f)
    (hμ : Known (readAt p) s (const p μ)) (m : ℕ) : Graded s u x v m n f 0 := by
  induction m generalizing f n with
  | zero => exact silent hf
  | succ m ih =>
    refine ⟨silent hf,?_⟩
    rw [trace_zero]
    apply ih
    · rw [hl]
      exact (Jet.fixed hμ (d_const _ _) _).mul (hf.le (by omega))
    rw [hl,lap_fixed,hl]

lemma grade (hf : Jet s n f) (hl : lap f = const p μ * f)
    (hμ : Known (readAt p) s (const p μ)) (hs : Sense s u x v (n+1) f F)
    (ht : Line.lap F = 0) (m : ℕ) : Graded s u x v m (n+1) f F := by
  cases m with
  | zero => exact hs
  | succ m =>
    refine ⟨hs,?_⟩
    rw [ht]
    exact lift_eigen (μ:=μ) (by rw [hl];exact (Jet.fixed hμ (d_const _ _) n).mul hf)
      (by rw [hl,lap_fixed,hl]) hμ m

end Ray

end Heat.Helmholtz.Rational
