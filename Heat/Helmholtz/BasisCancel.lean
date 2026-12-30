module

public import Heat.Helmholtz.BasisRelation

@[expose] public section

/-! At a slot with a regular linear equation clear powers of its leading coefficient to reduce to lower variables. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}


variable {a b : Ω → R}

def Clears (S : Subring (Ω → R)) (a b f g : Ω → R) :=
  ∃ (m : ℕ) (z : Ω → R), z ∈ S ∧ ∀ x, a x * f x + b x = 0 → a x ^ m * g x = z x

lemma reduce (hp : Below S P) (ha : a ∈ S) (hb : b ∈ S) :
    Clears S a b f (P.eval f) := by
  induction hp with
  | scalar h =>
    rw [eval_C]
    exact ⟨0,_,h,fun x _ => by rw [pow_zero,one_mul]⟩
  | X =>
    rw [eval_X]
    exact ⟨1,-b,S.neg_mem hb,fun x hx => by rw [pow_one,Pi.neg_apply];exact eq_neg_of_add_eq_zero_left hx⟩
  | add _ _ ih jh =>
    obtain ⟨m,y,hy,he⟩ := ih
    obtain ⟨n,z,hz,hk⟩ := jh
    rw [eval_add]
    refine ⟨m+n,_,S.add_mem (S.mul_mem (S.pow_mem ha n) hy)
      (S.mul_mem (S.pow_mem ha m) hz),fun x hx => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,Pi.pow_apply,
      ←he x hx,←hk x hx,pow_add]
    ring
  | mul _ _ ih jh =>
    obtain ⟨m,y,hy,he⟩ := ih
    obtain ⟨n,z,hz,hk⟩ := jh
    rw [eval_mul]
    refine ⟨m+n,_,S.mul_mem hy hz,fun x hx => ?_⟩
    rw [Pi.mul_apply,Pi.mul_apply,←he x hx,←hk x hx,pow_add]
    ring

def LinearAt (X : ℕ → Ω → R) (U : Ultrafilter Ω) (n : ℕ) (x : Ω) :=
  ∃ a ∈ Low X n, ∃ b ∈ Low X n, Vanishes U (a * X n + b) ∧ a x * X n x + b x = 0 ∧ a x ≠ 0

lemma dependent_step [IsDomain R] {x : Ω} (h : Holds X U n x) (hl : LinearAt X U n x) :
    Holds X U (n+1) x := by
  intro f hf hz
  obtain ⟨P,hp,rfl⟩ := write hf
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := hl
  obtain ⟨m,z,hz',he⟩ := reduce (f:=X n) hp ha hb
  have hh : z x = 0 := h z hz' (by
    filter_upwards [h₁,hz] with y hy hy'
    rw [←he y hy,hy',mul_zero])
  exact (mul_eq_zero.mp ((he x h₂).trans hh)).resolve_left (pow_ne_zero m h₃)

end ODEBasis

end Heat.Helmholtz.Rational
