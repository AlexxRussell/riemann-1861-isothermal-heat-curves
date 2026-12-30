module

public import Heat.Helmholtz.ShapeCodazzi

@[expose] public section

/-! A symmetric projection of trace one is the projection onto a constant nonisotropic complex line. -/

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

variable {q : Q p} {J : Module.End (Q p) (V p)}

lemma Regular.div_center (h : Regular u) :
    divg (center u) = 2 - u*delta u := by
  rw [divg_eq]
  have he (i : Fin 3) : move (base p i) (center u) i =
      1 - (G u i)*(G u i) - u*move (base p i) (G u) i := by
    rw [move_center,plane,base_dot]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,base,Pi.single_eq_same]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  change (∑ _ : Fin 3, (1 : Q p)) - (G u ⬝ᵥ G u) - _ = _
  rw [h.potential.1,← divg_eq,delta,Fin.sum_univ_three]
  ring

lemma Projector.column (h : Projector C) (ht : divg C = 1) :
    ∃ P : V p, (∀ A, move A P = 0) ∧ move P C = P ∧ IsUnit (P ⬝ᵥ P) := by
  have he : ∃ i, ev p (move (base p i) C i) ≠ 0 := by
    by_contra! hn
    have hh := congrArg (ev p) ht
    rw [divg_eq,map_sum,map_one] at hh
    simp [hn] at hh
  obtain ⟨i,hi⟩ := he
  refine ⟨move (base p i) C,fun A => ?_,h.idem _,?_⟩
  · rw [h.constant,move_base]
    exact (jacobi C).map_zero
  rw [h.symmetric,h.idem,dotProduct_comm,base_dot]
  exact unit hi

lemma PlaneFrame.projector (hf : PlaneFrame N P R q) (h : Tangent N J)
    (ht : trace3 J = 1) (hp : J P = P) (A : V p) :
    J A = (q*(A ⬝ᵥ P)) • P := by
  have he := hf.trace h
  rw [ht,hp,hf.inv] at he
  have hr : q * (J R ⬝ᵥ R) = 0 := by linear_combination -he
  have hs := hf.decompose (J R)
  rw [h.normal,h.symmetric R P,hp,dotProduct_comm P R,hf.left,mul_zero,hr,zero_smul,
    zero_smul,zero_smul,zero_add,zero_add] at hs
  rw [hf.apply h,hp,hs,smul_zero,add_zero]

end Heat.Helmholtz.Elliptic
