module

public import Heat.Flows.ShearLimitDichotomy
public import Heat.Flows.MovingGerms

public import Mathlib.RingTheory.Localization.Integer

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

open Heat.Helmholtz.Null

lemma germ_real {o : Point} {a b c d e : germs o}
    (he : a*a+b*b+c*c+d*d+e*e = 0) : a = 0 := by
  obtain ⟨A,hA,rfl⟩ := rep a
  obtain ⟨B,hB,rfl⟩ := rep b
  obtain ⟨C,hC,rfl⟩ := rep c
  obtain ⟨D,hD,rfl⟩ := rep d
  obtain ⟨E,hE,rfl⟩ := rep e
  apply (zero_iff hA).mpr
  have hh := (zero_iff (((((hA.mul hA).add (hB.mul hB)).add (hC.mul hC)).add
    (hD.mul hD)).add (hE.mul hE))).mp he
  filter_upwards [hh] with x hx
  change A x*A x+B x*B x+C x*C x+D x*D x+E x*E x = 0 at hx
  nlinarith [sq_nonneg (B x),sq_nonneg (C x),sq_nonneg (D x),sq_nonneg (E x)]

lemma clear {o : Point} (f : Fin 5 → Frac o) :
    ∃ r : Frac o, r ≠ 0 ∧ ∀ i, ∃ y : germs o, incl y = r*f i := by
  obtain ⟨⟨r,hr⟩,he⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (germs o)) f
  refine ⟨incl r,incl_ne.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr),?_⟩
  intro i
  obtain ⟨y,hy⟩ := he i
  change algebraMap (germs o) (Frac o) y = r • f i at hy
  rw [Algebra.smul_def] at hy
  exact ⟨y,hy⟩

end Proportion
end Shear
end Moving
end Heat.Flows
