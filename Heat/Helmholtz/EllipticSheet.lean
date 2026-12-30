module

public import Heat.Helmholtz.EllipticFlat

@[expose] public section

/-! The characteristic connection in a frame with nonzero complex squared length. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

def Skew (N B : V p) (r : Q p) :=
  ∀ A C, move A N ⬝ᵥ C = move C N ⬝ᵥ A +
    r*((A ⬝ᵥ N)*(C ⬝ᵥ B)-(A ⬝ᵥ B)*(C ⬝ᵥ N))

structure Sheet (N B : V p) (r k : Q p) : Prop where
  regular : IsUnit (N ⬝ᵥ N)
  skew : Skew N B r
  accel : ∃ m : Q p, move N N = m • N - (k*(N ⬝ᵥ N)) • B

structure Ray (N B L : V p) : Prop where
  transverse : IsUnit (L ⬝ᵥ B)
  tangent : L ⬝ᵥ N = 0
  null : L ⬝ᵥ L = 0
  asymptotic : L ⬝ᵥ move L N = 0

lemma skew (ha : N = G f + z • B) (hb : B = G g)
    (hr : G z = h • N + k • B) : Skew N B h := by
  intro A C
  have he (U : V p) : move U N = move U (G f) + along U z • B + z • move U B := by
    rw [ha,move_add,move_smul,add_assoc]
  have hs (U : V p) : along U z = h*(U ⬝ᵥ N) + k*(U ⬝ᵥ B) := by
    rw [along,hr,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  simp only [he,add_dotProduct,smul_dotProduct,smul_eq_mul,hs,dotProduct_comm B]
  rw [hb]
  have hh := hess_symm f A C
  have hk := hess_symm g A C
  unfold hess at hh hk
  rw [hh,hk]
  ring

lemma sheet (hu : IsUnit (N ⬝ᵥ N)) (hs : Skew N B h)
    (hg : G (N ⬝ᵥ N) = (2*m) • N - (2*(h+k)*(N ⬝ᵥ N)) • B) : Sheet N B h k := by
  refine ⟨hu,hs,m-h*(N ⬝ᵥ B),vector_ext fun A => ?_⟩
  have ha := along_norm A N
  rw [along,hg,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at ha
  rw [dotProduct_comm A (move N N),hs N A,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  apply (two p).mul_left_cancel
  linear_combination -ha

lemma Sheet.normal (hS : Sheet N B h k) (hL : Ray N B L) :
    move N N ⬝ᵥ L = -k*(N ⬝ᵥ N)*(L ⬝ᵥ B) := by
  obtain ⟨m,hm⟩ := hS.accel
  rw [hm,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    dotProduct_comm N L,dotProduct_comm B L,hL.tangent]
  ring

lemma Sheet.vertical (hS : Sheet N B h k) (hL : Ray N B L) :
    move L N ⬝ᵥ N = (-(h+k)*(L ⬝ᵥ B))*(N ⬝ᵥ N) := by
  rw [hS.skew L N,hS.normal hL,hL.tangent]
  ring

lemma Sheet.rotate (hS : Sheet N B h k) (hL : Ray N B L) :
    move N L ⬝ᵥ N = k*(N ⬝ᵥ N)*(L ⬝ᵥ B) := by
  have hh := along_dot N L N
  rw [hL.tangent,along_zero,dotProduct_comm L,hS.normal hL] at hh
  linear_combination -hh

lemma Ray.transport (hL : Ray N B L) (A : V p) : L ⬝ᵥ move A L = 0 := by
  have hh := along_norm A L
  rw [hL.null,along_zero,dotProduct_comm (move A L)] at hh
  exact (two p).mul_left_cancel (by rw [← hh,mul_zero])

end Heat.Helmholtz.Elliptic
