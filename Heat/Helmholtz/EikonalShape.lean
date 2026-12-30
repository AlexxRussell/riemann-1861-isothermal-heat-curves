module

public import Heat.Helmholtz.EikonalNull

@[expose] public section

/-! A symmetric unit field with a null asymptotic direction has a single principal curvature on its complex tangent plane. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

def plane (N A : V p) := A - (A ⬝ᵥ N) • N

def Shape (N L : V p) (k t : Q p) :=
  ∀ A : V p, move A N = k • plane N A + (t*(A ⬝ᵥ L)) • L

lemma plane_form (N A C : V p) :
    plane N A ⬝ᵥ C = (A ⬝ᵥ C)-(A ⬝ᵥ N)*(C ⬝ᵥ N) := by
  rw [plane,sub_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm N]

lemma UnitRay.diagonal (h : UnitRay N B L) (hk : move L N = k • L) (A : V p) :
    ∃ t : Q p, move A N = k • plane N A + t • L := by
  let W := move A N - k • plane N A
  have hl : L ⬝ᵥ W = 0 := by
    rw [show W = move A N - k • plane N A from rfl,dotProduct_sub,dotProduct_comm L (move A N),h.closed A L,
      hk,smul_dotProduct,dotProduct_smul,dotProduct_comm L (plane N A),plane_form,h.tangent,
      mul_zero,sub_zero,dotProduct_comm L A,sub_self]
  have hn : W ⬝ᵥ N = 0 := by
    rw [show W = move A N - k • plane N A from rfl,sub_dotProduct,h.normal,smul_dotProduct,plane_form,h.one,
      mul_one,sub_self,smul_zero,sub_self]
  obtain ⟨t,ht⟩ := null_multiple h.null h.transverse h.tangent h.one hl hn
  exact ⟨t,by rw [← ht]; unfold W; rw [add_sub_cancel]⟩

theorem UnitRay.shape (h : UnitRay N B L) : ∃ k t, Shape N L k t := by
  obtain ⟨k,hk⟩ := h.eigen
  obtain ⟨c,hc⟩ := h.diagonal hk B
  obtain ⟨q,hq⟩ := h.transverse.exists_left_inv
  refine ⟨k,c*q,fun A => ?_⟩
  obtain ⟨t,ht⟩ := h.diagonal hk A
  have he := h.closed A B
  rw [hc,ht,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct,plane_form,plane_form,dotProduct_comm B A,
    dotProduct_comm L A] at he
  simp only [smul_eq_mul] at he
  have hh : t = c*q*(A ⬝ᵥ L) := by
    linear_combination q*he - t*hq
  rw [ht,hh]

end Heat.Helmholtz.Elliptic
