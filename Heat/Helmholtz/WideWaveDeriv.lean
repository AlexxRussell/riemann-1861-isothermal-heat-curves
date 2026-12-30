module

public import Heat.Helmholtz.WideWaveCodes

@[expose] public section

/-! Principal and shifted moments commute with addition and differentiation. -/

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

lemma act_add (u v : germs p) (P A B D E : RingC) :
    act u v P (A+D) (B+E) = act u v P A B + act u v P D E := by
  simp only [act,mul_add,map_add]
  abel

lemma act_scalar (u v : germs p) (P A B : RingC) (a : germs p) :
    act u v P (scalar a * A) (scalar a * B) = Line.ev a * act u v P A B := by
  rw [act,mul_left_comm P (scalar a),mul_left_comm P (scalar a),scalar,form_C,form_C,
    act,mul_add]

lemma Symbol.add (h : Symbol u v n F X Y) (k : Symbol u v n G Z T) :
    Symbol u v n (F+G) (X+Z) (Y+T) := by
  refine ⟨h.toLayer.add k.toLayer,fun P hp => ?_,fun P hp => ?_⟩
  · rw [Conic.form_add,h.value P hp,k.value P hp,
      TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_add,act_add]
  rw [Line.lap_add,Conic.form_add,h.shift P hp,k.shift P hp,←mul_add,
    TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_add,act_add]

lemma Symbol.deriv (h : Symbol u v (n+1) F X Y) (i : Fin 3) :
    Symbol u v n (Line.grad F i) (plain (coord i)*X) (plain (coord i)*Y) := by
  refine ⟨h.toLayer.deriv i,fun P hp => ?_,fun P hp => ?_⟩
  · rw [Line.grad,←Conic.symbol (h.now (n+1) (by omega)).2 i hp,
      h.value _ ((deg_mul hp (coord_degree i)).trans (by omega))]
    simp only [act,mul_assoc,fst_times,fst_plain]
  rw [Line.grad,Line.lap_diff,←Conic.symbol (h.next n (by omega)).2 i hp,
    h.shift _ ((deg_mul hp (coord_degree i)).trans (by omega))]
  simp only [act,mul_assoc,snd_times,snd_plain,fst_plain,zero_mul,add_zero]

end WideWave

end Heat.Helmholtz.Rational
