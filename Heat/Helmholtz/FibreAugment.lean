module

public import Heat.Helmholtz.DrivePair

@[expose] public section

/-! Adjoin an analytic trial line to the family of actual solutions. -/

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

def base (p : Ω → Point) : Option Ω → Point := fun x => x.elim 0 p

def old (p : Ω → Point) : Batch (base p) →+* Batch p where
  toFun F := fun x => F (some x)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def trial (p : Ω → Point) : Batch (base p) →+* germs 0 :=
  Pi.evalRingHom (fun x => germs (base p x)) none

def extra (p : Ω → Point) := (evaluate 0).comp (trial p)

def join (a : I → Batch p) (Y : I → germs 0) (j : I) : Batch (base p)
  | none => Y j
  | some x => a j x

lemma ext {A B : Batch (base p)} (h : old p A = old p B) (k : trial p A = trial p B) :
    A = B := by
  funext x
  cases x
  · exact k
  exact congrFun h _

lemma origin_old (a : I → Batch p) (Y : I → germs 0) (l : Fin 3) :
    old p ∘ data l (join a Y) = data l a := by
  funext ⟨j,n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.comp_apply,data_succ,data_succ]
    exact congrArg (d l) ih

lemma origin_trial (a : I → Batch p) (Y : I → germs 0) (l : Fin 3) :
    trial p ∘ data l (join a Y) = ODEBasis.derivatives (Ray.ordinary 0 l) Y := by
  funext ⟨j,n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.comp_apply,data_succ]
    change Line.grad _ l = (Ray.ordinary 0 l).act^[n+1] _
    rw [Function.iterate_succ_apply']
    exact congrArg (Ray.ordinary 0 l).act ih

lemma origin_extra (a : I → Batch p) (Y : I → germs 0) (l : Fin 3) :
    extra p ∘ data l (join a Y) = readings l Y :=
  congrArg (fun z => evaluate 0 ∘ z) (origin_trial a Y l)

lemma preserve {t : I → Batch (base p)} (h : Compatible (old p ∘ t) (extra p ∘ t))
    {F : Batch (base p)} (hk : Known (readAt (base p)) t F) (he : old p F = 0) :
    extra p F = 0 := by
  obtain ⟨a,b,ha,hb⟩ := hk
  have hz : applyAt (old p ∘ t) b = 0 := by rw [←map_applyAt,←hb,map_mul,he,mul_zero]
  have ht := h _ hz
  rw [←map_applyAt,←hb,map_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (ha none)

lemma extend {t : I → Batch (base p)} {b : J → Batch (base p)}
    (h : Compatible (old p ∘ t) (extra p ∘ t))
    (hk : ∀ j, Known (readAt (base p)) t (b j)) :
    Compatible (old p ∘ b) (extra p ∘ b) := by
  intro q hq
  rw [←map_applyAt] at hq ⊢
  exact preserve h (keep_known hk (.poly q)) hq

end Fibre

end Heat.Helmholtz.Rational
