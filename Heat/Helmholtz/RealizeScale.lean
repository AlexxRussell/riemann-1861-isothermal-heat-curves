module

public import Heat.Helmholtz.RealizePatch

@[expose] public section

/-! Cross multiplication permits the Gram determinant to clear all label derivatives without enlarging the marked state. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

def Cleared (φ : Transfer s o) (f : Batch p) (a : germs o) :=
  ∃ w u, Send φ w u ∧ IsUnit u ∧ Send φ (w*f) (u*a)

lemma Send.cleared (h : Send φ f a) : Cleared φ f a :=
  ⟨1,1,Send.one _,isUnit_one,by rw [one_mul,one_mul];exact h⟩

lemma Cleared.eq (h : Cleared φ f a) (k : Send φ f b) : a = b := by
  obtain ⟨w,u,hw,hu,h⟩ := h
  exact hu.mul_left_cancel (h.eq (hw.mul k) rfl)

lemma Cleared.mul (x : Cleared φ f a) (y : Cleared φ g b) : Cleared φ (f*g) (a*b) := by
  obtain ⟨w,u,hw,hu,h⟩ := x
  obtain ⟨v,z,hv,hz,k⟩ := y
  refine ⟨w*v,u*z,hw.mul hv,hu.mul hz,?_⟩
  rw [mul_mul_mul_comm w v,mul_mul_mul_comm u z]
  exact h.mul k

lemma Cleared.sub (x : Cleared φ f a) (y : Cleared φ g b) : Cleared φ (f-g) (a-b) := by
  obtain ⟨w,u,hw,hu,h⟩ := x
  obtain ⟨v,z,hv,hz,k⟩ := y
  refine ⟨w*v,u*z,hw.mul hv,hu.mul hz,?_⟩
  rw [mul_sub,mul_sub,mul_right_comm w v,mul_right_comm u z,mul_assoc w v,mul_assoc u z]
  exact (h.mul hv).sub (hw.mul k)

lemma Cleared.grad (h : Cleared φ f a) (i : Fin 3) :
    Cleared φ (d i f) (Line.grad a i) := by
  obtain ⟨w,u,hw,hu,h⟩ := h
  refine ⟨w*w,u*u,hw.mul hw,hu.mul hu,?_⟩
  have hd := (hw.mul (h.grad i)).sub ((hw.grad i).mul h)
  rw [d_mul,Line.grad,Null.diff_mul] at hd
  convert hd using 1
  · ring
  unfold Line.grad
  ring

lemma Cleared.sum [Fintype J] {t : J → Batch p} {v : J → germs o}
    (h : ∀ j, Cleared φ (t j) (v j)) : Cleared φ (∑ j,t j) (∑ j,v j) := by
  classical
  generalize (Finset.univ : Finset J) = T
  induction T using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact (Send.zero _).cleared
  | @insert j T hj ih =>
    rw [sum_insert hj,sum_insert hj,←sub_neg_eq_add,←sub_neg_eq_add,
      ←zero_sub,←zero_sub]
    exact (h j).sub ((Send.zero _).cleared.sub ih)

lemma Cleared.gram (hf : Cleared φ f a) (hg : Cleared φ g b) :
    Cleared φ (Rational.gram f g) (Line.grad a ⬝ᵥ Line.grad b) :=
  Cleared.sum (fun i => (hf.grad i).mul (hg.grad i))

end Realize

end Heat.Helmholtz.Rational
