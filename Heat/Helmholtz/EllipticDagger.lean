module

public import Heat.Helmholtz.EllipticSheet

@[expose] public section

/-! Codazzi in the unnormalized characteristic frame. This avoids choosing an integrating factor for a null covector. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

lemma Sheet.torsion (hS : Sheet N B h k) (hL : Ray N B L) :
    move (move L N - move N L) N ⬝ᵥ L =
      k*(h+2*k)*(N ⬝ᵥ N)*(L ⬝ᵥ B)^2 := by
  have hr : L ⬝ᵥ (move L N - move N L) = 0 := by
    rw [dotProduct_sub,hL.asymptotic,hL.transport,sub_self]
  rw [hS.skew _ L,rank_normal hL.null hL.transverse hL.tangent hL.asymptotic hr
    hS.regular (hS.vertical hL),hL.tangent,sub_dotProduct,hS.vertical hL,hS.rotate hL]
  ring

lemma Sheet.first (hS : Sheet N B h k) (hL : Ray N B L) :
    move N (move L N) ⬝ᵥ L = (h+k)*k*(N ⬝ᵥ N)*(L ⬝ᵥ B)^2 := by
  have hh := along_dot N L (move L N)
  rw [hL.asymptotic,along_zero,dotProduct_comm (move N L),
    rank_normal hL.null hL.transverse hL.tangent hL.asymptotic (hL.transport N)
      hS.regular (hS.vertical hL),hS.rotate hL,dotProduct_comm L (move N (move L N))] at hh
  linear_combination -hh

lemma Sheet.second (hS : Sheet N B h k) (hL : Ray N B L) (hk : along L k = l*(L ⬝ᵥ B)) :
    move L (move N N) ⬝ᵥ L = -(N ⬝ᵥ N)*
      (k*(move L B ⬝ᵥ L)+(l-2*k*(h+k))*(L ⬝ᵥ B)^2) := by
  obtain ⟨m,hm⟩ := hS.accel
  rw [hm,move_sub,move_smul,move_smul,along_mul,hk,along_norm,hS.vertical hL]
  simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm N L,
    dotProduct_comm B L,dotProduct_comm (move L N) L,hL.tangent,hL.asymptotic]
  ring

theorem dagger (hS : Sheet N B h k) (hL : Ray N B L) (hk : along L k = l*(L ⬝ᵥ B)) :
    k*(move L B ⬝ᵥ L)+(l+k^2)*(L ⬝ᵥ B)^2 = 0 := by
  have hh := congrArg (fun A => A ⬝ᵥ L) (flat L N N)
  simp only [sub_dotProduct,hS.second hL hk,hS.first hL,hS.torsion hL] at hh
  apply hS.regular.mul_left_cancel
  linear_combination -hh

theorem derivative_test (hS : Sheet N B h k) (hL : Ray N B L) :
    k*(move L B ⬝ᵥ L)+(along L k+k^2*(L ⬝ᵥ B))*(L ⬝ᵥ B) = 0 := by
  obtain ⟨l,hl⟩ := hL.transverse.exists_left_inv
  have hh := dagger hS hL (l:=along L k*l) (by rw [mul_assoc,hl,mul_one])
  linear_combination hh - along L k * (L ⬝ᵥ B) * hl

end Heat.Helmholtz.Elliptic
