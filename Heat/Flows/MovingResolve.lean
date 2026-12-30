module

public import Heat.Flows.MovingTriad

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

def Triad.rows (E : Triad K) : Matrix (Fin 3) (Fin 3) K := ![E.r,E.d,E.t]
def Triad.dual (E : Triad K) (O z : K) : Matrix (Fin 3) (Fin 3) K :=
  of fun i j => ![O⁻¹ • E.r,z • E.d,z • E.t] j i

variable {E : Triad K} {O z : K}

namespace Metric
variable (m : Metric E O z)
include m

lemma inverse : E.rows * E.dual O z = 1 := by
  ext i j
  change (E.rows i ⬝ᵥ ![O⁻¹ • E.r,z • E.d,z • E.t] j) = _
  fin_cases i <;> fin_cases j <;>
    simp [Triad.rows,dotProduct_smul,m.rr,m.rd,m.rt,m.dr,m.dd,m.dt,m.tr,
      m.td,m.tt,m.nzO,m.nz]

lemma reverse : E.dual O z * E.rows = 1 := mul_eq_one_comm.mp m.inverse

lemma reconstruct (v : Vec K) :
    v = E.lin ((v ⬝ᵥ E.r)/O) ((v ⬝ᵥ E.d)*z) ((v ⬝ᵥ E.t)*z) := by
  have he : E.dual O z *ᵥ (E.rows *ᵥ v) = v := by rw [mulVec_mulVec,m.reverse,one_mulVec]
  refine he.symm.trans ?_
  funext i
  simp [Triad.dual,Triad.rows,Triad.lin,mulVec,dotProduct,Fin.sum_univ_three,div_eq_mul_inv]
  ring

lemma coeff {v : Vec K} {a b c : K}
    (ha : v ⬝ᵥ E.r = a*O) (hb : v ⬝ᵥ E.d = b/z) (hc : v ⬝ᵥ E.t = c/z) :
    v = E.lin a b c := by
  rw [m.reconstruct v,ha,hb,hc]
  simp [m.nzO,m.nz]

end Metric

end Moving
end Heat.Flows
