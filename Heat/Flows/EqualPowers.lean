module

public import Heat.Flows.EqualRadius

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


/-- Powers of any such quadratic give nilpotent chains of unbounded length. -/
lemma power_step {c l : ℝ} (ha : AnalyticAt ℝ f x)
    (hg : gradient f x ⬝ᵥ gradient f x = c*f x) (hl : laplacian f x = l) (n : ℕ) :
    laplacian (fun z => f z ^ (n+1)) x = ((n:ℝ)+1)*(c*n+l) * f x ^ n := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    have hF : AnalyticAt ℝ (fun z => f z ^ (n+1)) x := ha.pow _
    have hs (i : Fin 3) : coordinate i (fun z => f z ^ (n+1)) x =
        ((n:ℝ)+1) * f x ^ n * coordinate i f x := by
      simpa only [coordinate,Function.update_eq_self,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        using ((partial_at' ha.differentiableAt i).fun_pow (n+1)).deriv
    have h : (∑ i, coordinate i f x * coordinate i f x) = c * f x := hg
    simp_rw [pow_succ _ (n+1)]
    rw [lap_product hF.contDiffAt ha.contDiffAt,hl,ih]
    simp_rw [hs,mul_assoc (((n:ℝ)+1)*f x ^ n)]
    rw [← Finset.mul_sum,h,Nat.cast_succ,pow_succ]
    ring

end EqualMetric
end Heat.Flows
