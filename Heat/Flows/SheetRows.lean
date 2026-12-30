module

public import Heat.Flows.SheetRepeat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

/-- The label operator on one section, divided by the positive
coefficient of the second pure Y derivative. -/
structure Row (p : Labels) where
  a : germs p
  b : germs p
  u : germs p
  v : germs p
  k : germs p

namespace Row

variable {S T : Row p}

def law (S : Row p) (f g : germs p) :=
  S.a*X (X f) + 2*S.b*X (Y f) + Y (Y f) + S.u*X f + S.v*Y f = S.k*g

def elliptic (S : Row p) := (evaluate p S.b)^2 < evaluate p S.a

def different (S T : Row p) :=
  evaluate p S.a ≠ evaluate p T.a ∨ evaluate p S.b ≠ evaluate p T.b

def combine (S T : Row p) : Rows p :=
  ⟨⟨S.a-T.a,S.b-T.b,S.a,S.b,S.u-T.u,S.v-T.v,S.k-T.k⟩,S.u,S.v,S.k⟩

lemma compare (hS : S.law f g) (hT : T.law f g) : Pair (S.combine T) f g := by
  refine ⟨?_,hS⟩
  simp only [combine]
  unfold law at hS hT
  linear_combination hS - hT

lemma resultant {a b c d : ℝ} (ha : b^2 < a) (hd : c ≠ 0 ∨ d ≠ 0) :
    c^2-4*c*d*b+4*d^2*a ≠ 0 := by
  by_cases h : d = 0
  · simpa [h] using pow_ne_zero 2 (hd.resolve_right (not_not.mpr h))
  have hh := mul_pos (sq_pos_of_ne_zero h) (sub_pos.mpr ha)
  nlinarith [sq_nonneg (c-2*b*d)]

lemma coprime (h : S.elliptic) (hd : S.different T) :
    evaluate p (S.combine T).res ≠ 0 := by
  simp only [combine,System.res,map_sub,map_add,map_mul,map_pow,map_ofNat]
  exact resultant h (hd.imp sub_ne_zero.mpr sub_ne_zero.mpr)

theorem finite_type {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Module.End ℝ V}
    (e : Model V p) (h : S.elliptic) (hd : S.different T)
    (hS : ∀ y, S.law (e.expr y) (e.expr (A y)))
    (hT : ∀ y, T.law (e.expr y) (e.expr (A y))) :
    Nonempty (Fields.Observation A 4) :=
  ⟨observation e _ (coprime h hd) fun y => compare (hS y) (hT y)⟩

end Row

end TwoSheet
end Heat.Flows
