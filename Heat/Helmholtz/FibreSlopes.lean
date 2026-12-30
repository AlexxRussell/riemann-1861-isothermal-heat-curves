module

public import Heat.Helmholtz.FibreDisplay

@[expose] public section

/-! On a finite collection of pivot charts the graph slopes are ordinary quotients of Cartesian moments. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

open Null (atPoint diff)
variable {A B C : Scalar} {U V W : germs o}

lemma Shows.quotient (h : Shows A U) (k : Shows B V) (hn : evaluate o V ≠ 0)
    (he : U = W * V) : Shows (fun x => A x / B x) W := by
  rw [k.here] at hn
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨hb,rfl⟩ := k
  obtain ⟨C,hc,rfl⟩ := Null.rep W
  refine ⟨ha.div hb hn,(Null.eq_iff _ _).mpr ?_⟩
  have ht := (Null.eq_iff ha (hc.mul hb)).mp he
  filter_upwards [ht,hb.continuousAt.eventually_ne hn] with x hx hy
  exact (div_eq_iff hy).mpr hx

lemma Shows.cross (h : Shows A U) (k : Shows B V) (i : Fin 3) :
    Shows (fun x => Helmholtz.tangent A B x i) ((Line.grad U ⨯₃ Line.grad V) i) := by
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨hb,rfl⟩ := k
  rw [Line.grad_at,Line.grad_at,Line.cross_pack]
  exact ⟨anaCoord (anaTangent ha hb) i,rfl⟩

def slope (a b c : Scalar) (i : Fin 3) (x : Point) :=
  Helmholtz.tangent c b x i / Helmholtz.tangent a b x i

def incline (a b c : Scalar) (i : Fin 3) (x : Point) :=
  Helmholtz.tangent a c x i / Helmholtz.tangent a b x i

lemma pivot {H : Fin 3 → germs o} (S : Invertible.Sheet H)
    (ha : Shows A (H 0)) (hb : Shows B (H 1)) (hc : Shows C (H 2)) :
    ∃ i, Shows (slope A B C i) S.m ∧ Shows (incline A B C i) S.l := by
  obtain ⟨i,hi⟩ := S.component
  refine ⟨i,(hc.cross hb i).quotient (ha.cross hb i) hi ?_,
    (ha.cross hc i).quotient (ha.cross hb i) hi ?_⟩
  · rw [S.graph,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,cross_self,smul_zero,add_zero,Pi.smul_apply,smul_eq_mul]
  rw [S.graph,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,Pi.smul_apply,smul_eq_mul]

end Fibre

end Heat.Helmholtz.Rational
