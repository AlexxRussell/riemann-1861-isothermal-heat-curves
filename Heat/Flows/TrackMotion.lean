module

public import Heat.Flows.TrackDerivative

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection


namespace Jet
variable {u w : Track p} {r s : GermRow p} {z : Four (Track p)} {T S : GermTable p}

def changeBy (v : Labels) (T : GermTable p) (z : Four (Track p)) (i : Fin 4) :=
  partialAt v (z i) - contract (T i) z

lemma op_sum {ι : Type} (f : ι → Poly p) (s : Finset ι) (u : Track p) :
    operate (∑ i ∈ s, f i) u = ∑ i ∈ s, operate (f i) u := by
  rw [operate,map_sum,LinearMap.sum_apply]
  rfl

lemma act_contract (v : Labels) (T : GermTable p) (z : Four (Track p)) (r : GermRow p) :
    contract (act v T r) z =
      (∑ j, operate (D v (r j)) (z j)) + ∑ i, operate (r i) (contract (T i) z) := by
  simp only [act,contract,op_add,op_sum,op_mul,Finset.sum_add_distrib,map_sum]
  rw [Finset.sum_comm]

lemma move_contract (v : Labels) (T : GermTable p) (z : Four (Track p)) (r : GermRow p) :
    partialAt v (contract r z) =
      contract (act v T r) z + contract r (changeBy v T z) := by
  rw [act_contract]
  simp only [changeBy,contract,map_sum,leibniz,map_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

lemma last (v : Labels) (T : GermTable p) (z : Four (Track p)) (r : GermRow p)
    (h : ∀ i, i ≠ 3 → partialAt v (z i) = contract (T i) z) :
    partialAt v (contract r z) =
      contract (act v T r) z + operate (r 3) (changeBy v T z 3) := by
  rw [move_contract v T]
  congr 1
  rw [contract,Finset.sum_eq_single 3]
  · intro i _ hi
    rw [changeBy,h i hi,sub_self,map_zero]
  simp

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
