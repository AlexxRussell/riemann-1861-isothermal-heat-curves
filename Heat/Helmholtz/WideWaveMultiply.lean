module

public import Heat.Helmholtz.WideWaveDeriv

@[expose] public section

/-! The shift of the principal row obeys the product rule under multiplication by an analytic coefficient. -/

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

lemma Symbol.step (h : Symbol u v n F X Y) (hp : P.natDegree ≤ 2*n)
    (a : germs p) (i : Fin 3) :
    Conic.form n (a * Line.grad F i) P =
      act u v P (scalar a*coord i*X.fst) (scalar a*coord i*Y.fst) := by
  rw [Line.grad,Conic.form_mul _ _ (low (h.now.next _)),
    ←Conic.symbol (h.now n (by omega)).2 _ hp,
    h.value _ ((deg_mul hp (coord_degree i)).trans (by omega)),
    mul_assoc (scalar a),mul_assoc (scalar a),act_scalar]
  simp only [act,mul_assoc]

lemma Symbol.cross (h : Symbol u v n F X Y) (hp : P.natDegree ≤ 2*n)
    (a : germs p) :
    Conic.form n (Line.grad a ⬝ᵥ Line.grad F) P =
      act u v P (linear (Line.grad a)*X.fst) (linear (Line.grad a)*Y.fst) := by
  rw [dotProduct,Fin.sum_univ_three,Conic.form_add,Conic.form_add,linear,
    Fin.sum_univ_three]
  simp only [h.step hp,add_mul,act_add]

lemma Symbol.mul (h : Symbol u v n F X Y) (a : germs p) :
    Symbol u v n (a*F) (mark a*X) (mark a*Y) := by
  refine ⟨h.toLayer.mul a,fun P hp => ?_,fun P hp => ?_⟩
  · rw [Conic.form_mul _ _ (low h.now),h.value P hp,fst_times,fst_times,fst_mark,act_scalar]
  have hz : Line.lap a*F ∈ vanish p n :=
    (vanish p n).mul_mem_left _ (h.now _ (by omega)).1
  rw [Recovery.lap_mul,Conic.form_add,Conic.form_add,Conic.form_zero hz,add_zero,
    two_mul,Conic.form_add,h.cross hp a,Conic.form_mul _ _ (low h.next),h.shift P hp,
    snd_times,snd_times,fst_mark,snd_mark,act_add,act_scalar]
  ring

end WideWave

end Heat.Helmholtz.Rational
