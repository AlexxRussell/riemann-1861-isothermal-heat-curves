module

public import Heat.Helmholtz.RaySteady

@[expose] public section

/-! A graph relation and its linearization determine both leading slope variations. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

variable {A B : Fin 3 → Batch p} {U V : Fin 3 → germs (p x)}

variable {C : Fin 3 → Batch p} {W : Fin 3 → germs (p x)}

lemma sense_dot (h : ∀ i, Sense s u x v (n+1) (A i) (U i))
    (k : ∀ i, Sense s u x v (n+1) (B i) (V i)) :
    Sense s u x v (n+1) (A ⬝ᵥ B) (U ⬝ᵥ readVec B x + readVec A x ⬝ᵥ V) := by
  simp only [dotProduct,←Finset.sum_add_distrib]
  exact Sense.sum fun i => (h i).mul (k i)

lemma sense_cross (h : ∀ i, Sense s u x v (n+1) (A i) (U i))
    (k : ∀ i, Sense s u x v (n+1) (B i) (V i)) (i : Fin 3) :
    Sense s u x v (n+1) ((A ⨯₃ B) i) ((U ⨯₃ readVec B x + readVec A x ⨯₃ V) i) := by
  have ht (j l : Fin 3) :
      Sense s u x v (n+1) (A j*B l - A l*B j)
        ((U j*B l x - U l*B j x) + (A j x*V l - A l x*V j)) := by
    convert ((h j).mul (k l)).sub ((h l).mul (k j)) using 1
    ring
  fin_cases i
  · exact ht 1 2
  · exact ht 2 0
  exact ht 0 1


lemma read_smul (g : Batch p) (A : Fin 3 → Batch p) (y : Ω) :
    readVec (g • A) y = g y • readVec A y := rfl

lemma read_cross (A B : Fin 3 → Batch p) (y : Ω) :
    readVec (A ⨯₃ B) y = readVec A y ⨯₃ readVec B y := by
  funext i
  fin_cases i <;> rfl

lemma eliminate (h : ∀ i, Sense s u x v (n+1) (A i) (U i))
    (k : ∀ i, Sense s u x v (n+1) (B i) (V i))
    (ht : ∀ i, Sense s u x v (n+1) (C i) (W i))
    (hr : Good (readAt p) ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)))
    (he : C = f • A + g • B) (hw : W = f x • U + g x • V) :
    Steady s u x v (n+1) f := by
  apply (sense_dot (sense_cross h k) (sense_cross h k)).cancel hr
  have ha : C ⨯₃ B = f • (A ⨯₃ B) := by
    rw [he,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,cross_self,smul_zero,add_zero]
  have hb : W ⨯₃ readVec B x + readVec C x ⨯₃ V =
      f x • (U ⨯₃ readVec B x + readVec A x ⨯₃ V) := by
    have he' : readVec C x = f x • readVec A x + g x • readVec B x := by rw [he];rfl
    rw [he',hw,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,smul_add,←cross_anticomm V (readVec B x),smul_neg]
    abel
  have hh := sense_dot (sense_cross h k) (sense_cross ht k)
  rw [ha,hb,read_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,←mul_add,mul_comm (f x),mul_comm f] at hh
  exact hh

end Ray

end Heat.Helmholtz.Rational
