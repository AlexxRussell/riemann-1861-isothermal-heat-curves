module

public import Heat.Helmholtz.WideWaveVariation

@[expose] public section

/-! An expression of lower order is silent both at the present order and after taking the reduced trace. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Ray (Graded)
open ConstantMode (chord normal metric vertical torsion)
variable {Ω I J : Type} [Fintype J] {q : Ω → Point} {s : I → Batch q} {t : J → Batch q}
  {x : Ω} {z : J → ℝ} {f g : Batch q} {F G : germs (q x)}
  {A B : Fin 3 → Batch q}

abbrev Watch (s : I → Batch q) (t : J → Batch q) (x : Ω) (z : J → ℝ)
    (n : ℕ) (f : Batch q) (F : germs (q x)) := Graded s t x z 1 n f F

lemma drop (h : Watch s t x z (n+2) f F) : Watch s t x z (n+1) f 0 := by
  refine ⟨Ray.silent h.now.jet,?_⟩
  rw [Ray.trace_zero]
  exact Ray.silent h.next.now.jet

lemma fixed_mul (h : Watch s t x z (n+2) f 0) (k : Watch s t x z (n+2) g G) :
    Watch s t x z (n+2) (f*g) (f x * G) := by
  simpa only [zero_mul,zero_add] using h.mul k (by omega)

lemma fixed_prod (h : Watch s t x z (n+2) f 0) (k : Watch s t x z (n+2) g 0) :
    Watch s t x z (n+2) (f*g) 0 := by
  simpa only [mul_zero] using fixed_mul h k

lemma fixed_cross (h : ∀ i, Watch s t x z (n+2) (A i) 0)
    (k : ∀ i, Watch s t x z (n+2) (B i) 0) (i : Fin 3) :
    Watch s t x z (n+2) ((A ⨯₃ B) i) 0 := by
  have he (i j) : Watch s t x z (n+2) (A i*B j - A j*B i) 0 := by
    simpa only [sub_zero] using (fixed_prod (h i) (k j)).sub (fixed_prod (h j) (k i))
  fin_cases i
  · exact he 1 2
  · exact he 2 0
  exact he 0 1

end WideWave

end Heat.Helmholtz.Rational
