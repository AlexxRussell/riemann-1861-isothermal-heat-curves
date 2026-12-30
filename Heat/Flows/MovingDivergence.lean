module

public import Heat.Flows.MovingSpace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {E : Triad K} {O z : K}

namespace Metric
variable (m : Metric E O z)
include m

lemma divergence (P : Space K) (v : Vec K) :
    P.div v = (act (P.walk E.r) v ⬝ᵥ E.r) / O + (act (P.walk E.d) v ⬝ᵥ E.d) * z +
      (act (P.walk E.t) v ⬝ᵥ E.t) * z := by
  let J : Matrix (Fin 3) (Fin 3) K := of fun i j => P.dir i (v j)
  have h : (E.rows * J * E.dual O z).trace = P.div v := by
    rw [trace_mul_cycle,m.reverse,one_mul]
    rfl
  have hd (i : Fin 3) : (E.rows * J * E.dual O z) i i =
      act (P.walk (E.rows i)) v ⬝ᵥ ![O⁻¹ • E.r,z • E.d,z • E.t] i := by
    have he : act (P.walk (E.rows i)) v = (E.rows * J) i := by
      funext j
      exact P.walk_apply _ _
    rw [he]
    rfl
  rw [← h,trace,Fin.sum_univ_three]
  simp only [diag_apply,hd]
  change (act (P.walk E.r) v ⬝ᵥ (O⁻¹ • E.r)) + (act (P.walk E.d) v ⬝ᵥ (z • E.d)) +
    (act (P.walk E.t) v ⬝ᵥ (z • E.t)) = _
  simp only [dotProduct_smul,smul_eq_mul]
  ring

end Metric

end Moving
end Heat.Flows
