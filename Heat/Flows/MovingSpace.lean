module

public import Heat.Flows.MovingResolve

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- Three commuting Cartesian derivatives. -/
structure Space (K : Type*) [Field K] where
  dir : Fin 3 → Derivation ℤ K K
  comm : ∀ i j x, dir i (dir j x) = dir j (dir i x)

namespace Space
variable (P : Space K)

def grad (f : K) : Vec K := fun i => P.dir i f
def walk (v : Vec K) : Derivation ℤ K K := ∑ i, v i • P.dir i
def div (v : Vec K) : K := ∑ i, P.dir i (v i)
def lap (f : K) : K := P.div (P.grad f)
def H (f : K) (u v : Vec K) : K := act (P.walk u) (P.grad f) ⬝ᵥ v

lemma walk_apply (v : Vec K) (f : K) : P.walk v f = v ⬝ᵥ P.grad f := by
  simp [walk,Fin.sum_univ_three,grad,dotProduct,_root_.smul_apply]

lemma div_smul (v : Vec K) (a : K) :
    P.div (a • v) = a*P.div v + P.walk v a := by
  simp only [div,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,walk_apply,dotProduct,grad,
    Fin.sum_univ_three]
  ring

lemma hess (f : K) (u v : Vec K) : P.H f u v = P.H f v u := by
  simp only [H,act,walk_apply,grad,dotProduct,Fin.sum_univ_three]
  rw [P.comm 1 0,P.comm 2 0,P.comm 2 1]
  ring

lemma twice (f : K) (u v : Vec K) : P.walk u (P.walk v f) =
    P.walk (act (P.walk u) v) f + P.H f u v := by
  rw [P.walk_apply v f,act_dot,P.walk_apply (act _ _),dotProduct_comm v]
  rfl

lemma bracket (u v : Vec K) (f : K) :
    P.walk u (P.walk v f) - P.walk v (P.walk u f) =
      P.walk (act (P.walk u) v - act (P.walk v) u) f := by
  rw [P.twice,P.twice,P.hess f u v]
  simp only [P.walk_apply,sub_dotProduct]
  ring

lemma bracket_mul {u v w : Vec K} {c : K}
    (h : act (P.walk u) v - act (P.walk v) u = c • w) (f : K) :
    P.walk u (P.walk v f) - P.walk v (P.walk u f) = c * P.walk w f := by
  rw [P.bracket,h,P.walk_apply,P.walk_apply,smul_dotProduct,smul_eq_mul]

end Space

end Moving
end Heat.Flows
