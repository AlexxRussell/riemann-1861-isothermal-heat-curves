module

public import Heat.Helmholtz.EikonalClass

@[expose] public section

/-! A complex orthogonal frame for the two principal directions, using the real vertical field. -/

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

open Singular (direction Components)
open Umbilic (walk speed)

variable {P R : V p} {α β γ : Q p}

structure PlaneFrame (N P R : V p) (q : Q p) : Prop where
  one : N ⬝ᵥ N = 1
  orth : N ⬝ᵥ P = 0
  cross : N ⨯₃ P = R
  inv : q * (P ⬝ᵥ P) = 1

variable {q : Q p}

lemma Regular.frame (h : Regular u) : ∃ P R q, PlaneFrame (G u) P R q := by
  let P := realV (transverse u)
  have hp : IsUnit (P ⬝ᵥ P) := (real_dot _ _) ▸ h.independent.map (emb p)
  obtain ⟨q,hq⟩ := hp.exists_left_inv
  exact ⟨P,G u ⨯₃ P,q,h.potential.1,(dotProduct_comm _ _).trans (tangent_kills u),rfl,hq⟩

lemma PlaneFrame.right (h : PlaneFrame N P R q) : R ⬝ᵥ N = 0 := by
  rw [← h.cross,dotProduct_comm]
  exact dot_self_cross _ _

lemma PlaneFrame.left (h : PlaneFrame N P R q) : R ⬝ᵥ P = 0 := by
  rw [← h.cross,dotProduct_comm]
  exact dot_cross_self _ _

lemma PlaneFrame.norm (h : PlaneFrame N P R q) : R ⬝ᵥ R = P ⬝ᵥ P := by
  rw [← h.cross,cross_dot_cross,h.one,h.orth,one_mul,zero_mul,sub_zero]

lemma PlaneFrame.decompose (h : PlaneFrame N P R q) (A : V p) :
    A = (A ⬝ᵥ N) • N + (q*(A ⬝ᵥ P)) • P + (q*(A ⬝ᵥ R)) • R := by
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero_iff.mp
  intro B
  have hh := Recovery.metric_formula N P A B
  dsimp only at hh
  rw [h.cross,h.norm,h.one,h.orth,zero_mul,sub_zero,one_mul,dotProduct_comm N A,
    dotProduct_comm P A,dotProduct_comm R A] at hh
  simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination q*hh + ((A ⬝ᵥ N)*(N ⬝ᵥ B)-(A ⬝ᵥ B))*h.inv

lemma PlaneFrame.toPlane (h : PlaneFrame N P R q) (A : V p) :
    plane N A = (q*(A ⬝ᵥ P)) • P + (q*(A ⬝ᵥ R)) • R := by
  rw [plane,sub_eq_iff_eq_add]
  convert h.decompose A using 1
  abel

end Heat.Helmholtz.Elliptic
