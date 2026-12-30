module

public import Heat.Helmholtz.WideWaveMultiply

@[expose] public section

/-! The three vertical derivatives give the common cubic tangent factor. -/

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
open Null (diff)
open Conic (coord coord_degree)
variable {F G a b : germs p} {V W : Fin 3 → germs p}
variable {X Y Z T : Coef}

open Umbilic (walk)

lemma Symbol.walk (h : Symbol u v (n+1) F X Y) (V : Fin 3 → germs p) :
    Symbol u v n (Umbilic.walk V F) (coded V*X) (coded V*Y) := by
  have hl (i : Fin 3) := (h.deriv i).mul (V i)
  rw [Umbilic.walk,dotProduct,coded,Fin.sum_univ_three,Fin.sum_univ_three]
  simpa only [add_mul,mul_assoc] using ((hl 0).add (hl 1)).add (hl 2)

def third (V : Fin 3 → germs p) (F : germs p) := Umbilic.walk V (Umbilic.walk V (Umbilic.walk V F))

lemma Symbol.third (h : Symbol u v 4 F X Y) (V : Fin 3 → germs p) :
    Symbol u v 1 (WideWave.third V F) (coded V^3*X) (coded V^3*Y) := by
  simpa only [WideWave.third,pow_succ,pow_zero,one_mul,mul_assoc] using
    ((h.walk V).walk V).walk V

lemma primitive (h : Conic.Sound 6 u) (ha : Line.lap u = 0) : Layer 5 u := by
  refine ⟨h,?_⟩
  rw [ha]
  exact fun i _ => ⟨(vanish p i).zero_mem,fun k _ => by
    rw [Ray.trace_zero]; exact (vanish p k).zero_mem⟩

lemma first_left (h : Conic.Sound 6 u) (ha : Line.lap u = 0) : Symbol u v 5 u 1 0 := by
  refine ⟨primitive h ha,fun P _ => ?_,fun P _ => ?_⟩
  · simp [act]
  simp [act,ha,Conic.form_zero (vanish p 5).zero_mem]

lemma first_right (h : Conic.Sound 6 v) (ha : Line.lap v = 0) : Symbol u v 5 v 0 1 := by
  refine ⟨primitive h ha,fun P _ => ?_,fun P _ => ?_⟩
  · simp [act]
  simp [act,ha,Conic.form_zero (vanish p 5).zero_mem]

end WideWave

end Heat.Helmholtz.Rational
