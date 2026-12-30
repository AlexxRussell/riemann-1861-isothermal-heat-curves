module

public import Heat.Flows.MovingExclusion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

abbrev Vec (K : Type*) := Fin 3 → K

structure Triad (K : Type*) where
  r : Vec K
  d : Vec K
  t : Vec K

def Triad.lin (E : Triad K) (a b c : K) : Vec K := a • E.r + b • E.d + c • E.t

def act (L : Derivation ℤ K K) (v : Vec K) : Vec K := fun i => L (v i)

lemma act_add (L : Derivation ℤ K K) (u v : Vec K) :
    act L (u + v) = act L u + act L v := by
  funext i
  simp [act]

lemma act_smul (L : Derivation ℤ K K) (x : K) (v : Vec K) :
    act L (x • v) = L x • v + x • act L v := by
  funext i
  simp [act,Derivation.leibniz,mul_comm,add_comm]

lemma act_dot (L : Derivation ℤ K K) (u v : Vec K) :
    L (u ⬝ᵥ v) = act L u ⬝ᵥ v + u ⬝ᵥ act L v := by
  simp only [act,dotProduct,Fin.sum_univ_three,Derivation.leibniz,smul_eq_mul,map_add]
  ring

structure Metric (E : Triad K) (O z : K) : Prop where
  nzO : O ≠ 0
  nz : z ≠ 0
  rr : E.r ⬝ᵥ E.r = O
  dd : E.d ⬝ᵥ E.d = z⁻¹
  tt : E.t ⬝ᵥ E.t = z⁻¹
  rd : E.r ⬝ᵥ E.d = 0
  rt : E.r ⬝ᵥ E.t = 0
  dt : E.d ⬝ᵥ E.t = 0

def coord (n : K) (v : Vec K) : Vec K →ₗ[K] K where
  toFun u := (u ⬝ᵥ v) * n
  map_add' u v := by rw [add_dotProduct,add_mul]
  map_smul' x u := by simp [smul_dotProduct,mul_assoc]

namespace Metric
variable {E : Triad K} {O z : K} (m : Metric E O z)
include m

lemma dr : E.d ⬝ᵥ E.r = 0 := by rw [dotProduct_comm,m.rd]
lemma tr : E.t ⬝ᵥ E.r = 0 := by rw [dotProduct_comm,m.rt]
lemma td : E.t ⬝ᵥ E.d = 0 := by rw [dotProduct_comm,m.dt]

lemma proj_d (a b c : K) : coord z E.d (E.lin a b c) = b := by
  change (E.lin a b c ⬝ᵥ E.d) * z = _
  simp [Triad.lin,add_dotProduct,smul_dotProduct,m.rd,m.dd,m.td,m.nz]

lemma proj_t (a b c : K) : coord z E.t (E.lin a b c) = c := by
  change (E.lin a b c ⬝ᵥ E.t) * z = _
  simp [Triad.lin,add_dotProduct,smul_dotProduct,m.rt,m.dt,m.tt,m.nz]

end Metric

end Moving
end Heat.Flows
