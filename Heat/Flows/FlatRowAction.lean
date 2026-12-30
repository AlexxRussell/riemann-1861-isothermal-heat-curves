module

public import Heat.Flows.FlatRows

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

variable {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}
    {M N : Law} {w : Labels → State}


lemma dot_basis (i : Fin 4) (v : State) : ∑ j, vector i j * v j = v i := by
  rw [Finset.sum_eq_single i]
  · simp [vector]
  · exact fun j _ hj => by rw [vector,Pi.single_eq_of_ne hj,zero_mul]
  · simp

def applyRow (A : Labels → Array4) (M : Law) (q : Labels) (v : State) :=
  M.a q * toLin (A q) v 1 + M.b q * toLin (A q) v 2 + M.c q * v 1 + M.d q * v 2

lemma contract (A : Labels → Array4) (M : Law) (q : Labels) (v : State) :
    (∑ j, row A M q j * v j) = applyRow A M q v := by
  simp only [row,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,dot_basis]
  rfl

namespace Fits

lemma first (h : Fits A B M N t q) (v : State) : toLin (A q) v 0 = v 1 := by
  change (∑ j, A q 0 j * v j) = _
  simp_rw [fun j => (h j).1]
  exact dot_basis 1 v

lemma second (h : Fits A B M N t q) (v : State) : toLin (B q) v 0 = v 2 := by
  change (∑ j, B q 0 j * v j) = _
  simp_rw [fun j => (h j).2.1]
  exact dot_basis 2 v

lemma transverse (h : Fits A B M N t q) (v : State) :
    applyRow A M q v + toLin (B q) v 2 = 0 := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => congrArg (· * v j) (h j).2.2.1)
  simp only [add_mul,Finset.sum_add_distrib,contract,zero_mul,Finset.sum_const_zero] at hh
  exact hh

lemma eigen (h : Fits A B M N t q) (v : State) :
    applyRow A N q v = t * v 0 := by
  rw [← contract]
  simp_rw [fun j => (h j).2.2.2,mul_assoc,← Finset.mul_sum,dot_basis]
end Fits

end Flat
end Reduced
end Heat.Flows
