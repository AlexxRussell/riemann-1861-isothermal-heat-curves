module

public import Heat.Flows.ZeroParameterPole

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


namespace Proportion

open TranslationODE


namespace Vanishing
variable {P : Model K} {X Y Z a b c d f g x y z : K}

structure Profile (P : Model K) (a b d : K) : Prop where
  j : P.i = P.j
  F : P.F = 0
  first : Coefficient P a
  middle : Coefficient P b
  last : Coefficient P d
  law : P.l = a*P.j⁻¹+b+P.j*d

theorem profile [CharZero K] (h : Equations P) (hi : P.i = P.j) (hf : P.F = 0) :
    ∃ a b d, Profile P a b d := by
  have ht : P.T (P.l/P.j) = 0 := by simp [Derivation.leibniz_div,h.tl,h.tj]
  obtain ⟨a,b,d,ha,hb,hd,hl⟩ := expand h ht (quadratic h hi hf) (ti h) (reciprocal h hi hf)
  refine ⟨a,b,d,hi,hf,ha,hb,hd,?_⟩
  have hn := h.nz
  field_simp at hl
  field_simp
  linear_combination hl

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
