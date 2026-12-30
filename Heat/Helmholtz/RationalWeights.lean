module

public import Heat.Helmholtz.RationalCube

@[expose] public section

/-! The terms from differentiating a variable Gram coefficient combine into the derivative of the weighted vector field. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

lemma Trace.weighted (hf : Trace s u x v f H 0) (hg : Trace s u x v g K 0)
    (hc : Trace s u x v c 0 0) :
    Trace s u x v (f*g*c)
      (fun i j => readAt p x (c*g) * H i j + readAt p x (c*f) * K i j)
      (fun i => 2 * (crossTerm x (c*g) H i + crossTerm x (c*f) K i)) := by
  convert (hf.mul hg).mul hc using 1
  · funext i j
    simp only [Pi.zero_apply,mul_zero,add_zero,map_mul]
    ring
  funext i
  simp only [crossTerm,Pi.zero_apply,mul_zero,add_zero,zero_add,Finset.sum_const_zero,
    Finset.mul_sum,←Finset.sum_add_distrib,d_mul,map_add,map_mul]
  simp only [←Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma Cubic.gram_weighted (hf : Cubic s u x v f A) (hg : Cubic s u x v g B)
    (hc : Trace s u x v c 0 0) :
    Trace s u x v (gram f g*c)
      (fun i j => Recovery.linear (c x • Line.grad (g x)) A i j +
        Recovery.linear (c x • Line.grad (f x)) B i j)
      (fun i => 2*(Recovery.traced (c x • Line.grad (g x)) A i +
        Recovery.traced (c x • Line.grad (f x)) B i)) := by
  have hh := Trace.sum fun k => (hf.trace k).weighted (hg.trace k) hc
  rw [gram,dotProduct,Finset.sum_mul]
  convert hh using 1
  · rfl
  · funext i j
    simp only [Finset.sum_apply,Finset.sum_add_distrib,Recovery.linear]
    rfl
  funext i
  simp only [Finset.sum_apply,←Finset.mul_sum,Finset.sum_add_distrib,crossTerm,Recovery.traced]
  rfl

lemma Cubic.gram_trace (hf : Cubic s u x v f A) (hg : Cubic s u x v g B) :
    Trace s u x v (gram f g)
      (fun i j => Recovery.linear (Line.grad (g x)) A i j +
        Recovery.linear (Line.grad (f x)) B i j)
      (fun i => 2*(Recovery.traced (Line.grad (g x)) A i +
        Recovery.traced (Line.grad (f x)) B i)) := by
  have h₂ : Jet s 2 1 := Jet.fixed Known.one (d_const p (fun _ => 1)) _
  have hl : Jet s 1 (Rational.lap (1 : Batch p)) := by
    have hd : ∀ i, d i (1 : Batch p) = 0 := d_const p (fun _ => 1)
    rw [lap_sum]
    simp only [hd,d_zero,Finset.sum_const_zero]
    exact Jet.zero
  simpa only [mul_one,Pi.one_apply,one_smul] using hf.gram_weighted hg (no_trace h₂ hl)

end Heat.Helmholtz.Rational
