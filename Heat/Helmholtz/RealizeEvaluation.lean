module

public import Heat.Helmholtz.RealizeExtension

@[expose] public section

/-! Transfer finite sums and polynomial identities to the target germ and to the marked value. -/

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

variable {φ : Transfer s o} {a : germs o}

lemma Send.polynomial {t : J → Batch p} {v : J → germs o}
    (h : ∀ j, Send φ (t j) (v j)) (q : Poly J) : Send φ (applyAt t q) (applyAt v q) := by
  induction q using MvPolynomial.induction_on with
  | C n =>
    rw [applyAt_C,applyAt_C]
    exact ⟨intCast_mem (algebra s) n,map_intCast φ.map n⟩
  | add f g hf hg => rw [map_add,map_add];exact hf.add hg
  | mul_X f j hf => rw [map_mul,map_mul,applyAt_X,applyAt_X];exact hf.mul (h j)

lemma Send.sum [Fintype J] {t : J → Batch p} {v : J → germs o}
    (h : ∀ j, Send φ (t j) (v j)) : Send φ (∑ j,t j) (∑ j,v j) := by
  classical
  generalize (Finset.univ : Finset J) = T
  induction T using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Send.zero _
  | @insert j T hj ih => rw [sum_insert hj,sum_insert hj];exact (h j).add ih

lemma Send.gram {b : germs o} (hf : Send φ f a) (hg : Send φ g b) :
    Send φ (Rational.gram f g) (Line.grad a ⬝ᵥ Line.grad b) :=
  Send.sum (fun i => (hf.grad i).mul (hg.grad i))

lemma Send.lap (hf : Send φ f a) : Send φ (Rational.lap f) (Line.lap a) := by
  rw [lap_sum,Recovery.trace_sum]
  exact Send.sum (fun i => (hf.grad i).grad i)

lemma Send.const {μ : Ω → ℝ} (h : Send φ (Rational.const p μ) a) :
    a = Null.const o (evaluate o a) := by
  have hg (i : Fin 3) : Line.grad a i = 0 := (h.grad i).eq (Send.zero _) (d_const _ _ _)
  apply sub_eq_zero.mp
  apply Line.separated
  intro n
  rw [←Recovery.jet_point]
  induction n with
  | zero => rw [Recovery.at_zero,Line.zero_jet,map_sub,Line.evaluate_const,sub_self]
  | succ n ih =>
    apply Recovery.raise ih
    intro i
    rw [Line.grad_sub,Pi.sub_apply,hg,Umbilic.grad_const,Pi.zero_apply,sub_zero]
    exact Ideal.zero_mem _

end Realize

end Heat.Helmholtz.Rational
