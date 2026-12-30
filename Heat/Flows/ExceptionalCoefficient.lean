module

public import Heat.Flows.ExceptionalSystem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional
structure Coeff (S : Frame K) (t : K) : Prop where
  basic : S.T t = 0
  fixed : E S t = 0

variable {S : Frame K} {a b y z : K}

namespace Coeff

lemma zero : Coeff S 0 := ⟨map_zero _,map_zero _⟩

lemma one : Coeff S 1 := ⟨S.T.map_one_eq_zero,(E S).map_one_eq_zero⟩

lemma nat (n : ℕ) : Coeff S (n : K) :=
  ⟨S.T.map_natCast n,(E S).map_natCast n⟩

lemma neg (h : Coeff S a) : Coeff S (-a) :=
  ⟨by rw [map_neg,h.basic,neg_zero],by rw [map_neg,h.fixed,neg_zero]⟩

lemma add (h : Coeff S a) (k : Coeff S b) : Coeff S (a+b) :=
  ⟨by rw [map_add,h.basic,k.basic,add_zero],by rw [map_add,h.fixed,k.fixed,add_zero]⟩

lemma sub (h : Coeff S a) (k : Coeff S b) : Coeff S (a-b) :=
  ⟨by rw [map_sub,h.basic,k.basic,sub_zero],by rw [map_sub,h.fixed,k.fixed,sub_zero]⟩

lemma mul (h : Coeff S a) (k : Coeff S b) : Coeff S (a*b) :=
  ⟨by simp [Derivation.leibniz,h.basic,k.basic],by simp [Derivation.leibniz,h.fixed,k.fixed]⟩

lemma pow (h : Coeff S a) (n : ℕ) : Coeff S (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma div (h : Coeff S a) (k : Coeff S b) : Coeff S (a/b) :=
  ⟨by simp [Derivation.leibniz_div,h.basic,k.basic],by simp [Derivation.leibniz_div,h.fixed,k.fixed]⟩

lemma inv (h : Coeff S a) : Coeff S a⁻¹ := by simpa using one.div h

end Coeff

lemma Linear.scale (h : Linear S y) (k : Coeff S a) : Linear S (a*y) :=
  ⟨by simp [Derivation.leibniz,k.basic,h.basic],
    by simp [Derivation.leibniz,k.fixed,h.twice]⟩

lemma Linear.sub (h : Linear S y) (k : Linear S z) : Linear S (y-z) :=
  ⟨by rw [map_sub,h.basic,k.basic,sub_zero],by rw [map_sub,map_sub,h.twice,k.twice]⟩

end Exceptional
end Shear
end Moving
end Heat.Flows
