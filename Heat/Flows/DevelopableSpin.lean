module

public import Heat.Flows.DevelopableRigidity
public import Heat.Flows.MovingDivergence

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

/-- Scalar flatness equation for any two frame vectors. -/
lemma spin (X Y P L N : Derivation ℤ K K) (a b c : K)
    (h : ∀ x, X (Y x)-Y (X x) = a*P x+b*L x+c*N x) (u v : Vec K) :
    X (act Y u ⬝ᵥ v)-Y (act X u ⬝ᵥ v) =
      a*(act P u ⬝ᵥ v)+b*(act L u ⬝ᵥ v)+c*(act N u ⬝ᵥ v)+
      (act Y u ⬝ᵥ act X v)-(act X u ⬝ᵥ act Y v) := by
  have hi : act X (act Y u)-act Y (act X u) =
      a • act P u+b • act L u+c • act N u := funext fun i => h (u i)
  have he := congrArg (fun x : Vec K => x ⬝ᵥ v) hi
  simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul] at he
  rw [act_dot,act_dot]
  linear_combination he

lemma bracket (U : Space K) (E : Triad K) (X Y : Derivation ℤ K K)
    (u v : Vec K) (hx : U.walk u = X) (hy : U.walk v = Y)
    {a b c : K} (he : act X v-act Y u = E.lin a b c) (x : K) :
    X (Y x)-Y (X x) = a*U.walk E.r x+b*U.walk E.d x+c*U.walk E.t x := by
  have h := U.bracket u v x
  rw [hx,hy,he] at h
  rw [h]
  simp only [Triad.lin,U.walk_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]

end Developable
end Moving
end Heat.Flows
