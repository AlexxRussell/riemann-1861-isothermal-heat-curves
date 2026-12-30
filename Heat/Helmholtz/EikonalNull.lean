module

public import Heat.Helmholtz.EllipticFinite

@[expose] public section

/-! The orthogonal complement of a unit normal and a transverse isotropic tangent is precisely the tangent line. -/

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

lemma null_span (hl : L ⬝ᵥ L = 0) (hb : IsUnit (L ⬝ᵥ B)) (hn : L ⬝ᵥ N = 0)
    (hu : N ⬝ᵥ N = 1) (ha : L ⬝ᵥ A = 0) (hc : A ⬝ᵥ N = 0) (hd : A ⬝ᵥ B = 0) :
    A = 0 := by
  have hh := null_formula hl hn hn B
  rw [hu,mul_one] at hh
  have ht : IsUnit ((L ⨯₃ B) ⬝ᵥ N) :=
    isUnit_of_mul_isUnit_left (hh ▸ (hb.pow 2).neg : IsUnit
      (((L ⨯₃ B) ⬝ᵥ N)*((L ⨯₃ B) ⬝ᵥ N)))
  have he : (L ⨯₃ B) ⬝ᵥ A = 0 := by
    apply ht.mul_right_cancel
    rw [← null_formula hl ha hn,hc,mul_zero,zero_mul]
  apply dotProduct_eq_zero_iff.mp
  intro X
  have hr := Recovery.metric_formula L B A X
  dsimp only at hr
  rw [cross_dot_cross,dotProduct_comm B L,hl,he,ha,dotProduct_comm B A,hd] at hr
  apply (hb.pow 2).mul_left_cancel
  linear_combination -hr

lemma null_multiple (hl : L ⬝ᵥ L = 0) (hb : IsUnit (L ⬝ᵥ B)) (hn : L ⬝ᵥ N = 0)
    (hu : N ⬝ᵥ N = 1) (ha : L ⬝ᵥ A = 0) (hc : A ⬝ᵥ N = 0) :
    ∃ k : Q p, A = k • L := by
  obtain ⟨q,hq⟩ := hb.exists_left_inv
  refine ⟨(A ⬝ᵥ B)*q,sub_eq_zero.mp (null_span hl hb hn hu ?_ ?_ ?_)⟩
  · rw [dotProduct_sub,dotProduct_smul,ha,hl,smul_zero,sub_zero]
  · rw [sub_dotProduct,smul_dotProduct,hc,hn,smul_zero,sub_zero]
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_assoc,hq,mul_one,sub_self]

def Closed (Y : V p) := ∀ A B, move A Y ⬝ᵥ B = move B Y ⬝ᵥ A

structure UnitRay (N B L : V p) : Prop extends Ray N B L where
  one : N ⬝ᵥ N = 1
  closed : Closed N

lemma UnitRay.normal (h : UnitRay N B L) (A : V p) : move A N ⬝ᵥ N = 0 := by
  have he := along_norm A N
  rw [h.one,along_one] at he
  exact (two p).mul_left_cancel (by rw [← he,mul_zero])

lemma UnitRay.parallel (h : UnitRay N B L) : move N N = 0 := by
  apply dotProduct_eq_zero_iff.mp
  intro A
  rw [h.closed,h.normal]

lemma UnitRay.eigen (h : UnitRay N B L) : ∃ k : Q p, move L N = k • L :=
  null_multiple h.null h.transverse h.tangent h.one h.asymptotic (h.normal L)

end Heat.Helmholtz.Elliptic
