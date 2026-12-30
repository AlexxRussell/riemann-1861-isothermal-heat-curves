module

public import Heat.Helmholtz.WitnessPowerThirdFlat

@[expose] public section

/-! On the second exceptional locus all three Gram entries are affine in exp(2x) along fibres. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

lemma speed₀ (p : Point) : Flows.gram A (second a) p 0 = A p^2 + E 2 p := by
  rw [Flows.gram,Flows.Cubic.dA.grad]
  simp [dot₃,E,A,sq]

lemma reduced_x (h : reduced a) (p : Point) : P a p = 0 := by
  norm_num [P,h.1,h.2.1]

lemma reduced_y (h : reduced a) (p : Point) : Q a p = -3*p 1 := by
  norm_num [Q,h.1,h.2.1]

lemma speed₁ (h : reduced a) (p : Point) :
    Flows.gram A (second a) p 1 = 2 * A p * second a p + E 2 p * (-3 * A p) := by
  rw [second,Flows.gram,Flows.Cubic.dA.grad,(profile a).gradient_B,reduced_x a h,reduced_y a h]
  simp only [Matrix.cons_val,Pi.smul_apply,smul_eq_mul,dot₃,B,A,Flows.Cubic.A,E]
  ring

lemma speed₂ (h : reduced a) (p : Point) :
    Flows.gram A (second a) p 2 =
    4 * second a p^2 + E 2 p * (18*A p^2 + 6 * second a p) := by
  have ht : Q a p^2 + T a p^2 = 18*p 1^2 + 6*F a p := by
    rw [reduced_y a h,F,reduced_x a h,T,h.1,h.2.1]
    linear_combination h.2.2
  rw [second,Flows.gram,(profile a).gradient_B,reduced_x a h]
  simp only [Matrix.cons_val,Pi.smul_apply,smul_eq_mul,dot₃,B,A,Flows.Cubic.A,E]
  linear_combination exp (p 0)^4 * ht

def rate (p : Point) := 2*E 2 p * field a p 0

lemma along_A : Along (field a) A (fun _ => 0) :=
  ⟨anaA,fun p => by rw [D_grad _ (anaA p),field,tangent,dot_self_cross]⟩

lemma along_B : Along (field a) (second a) (fun _ => 0) :=
  ⟨anaB a,fun p => by rw [D_grad _ (anaB a p),field,tangent,dot_cross_self]⟩

lemma along_E : Along (field a) (E 2) (rate a) :=
  (Along.coord (field a) 0).exp.sq.change fun p => by rw [rate,E];ring

lemma along_rate : Along (field a) (rate a) (adv (field a) (rate a)) :=
  ⟨fun p => (anaAdv (anaTangent (anaA p) (anaB a p)) ((along_E a).ana p)).congr
    (Eventually.of_forall fun x => (along_E a).slope x),fun _ => rfl⟩

end Third

end Power

end Heat.Helmholtz.Witness
