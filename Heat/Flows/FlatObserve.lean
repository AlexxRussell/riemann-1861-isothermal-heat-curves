module

public import Heat.Flows.FlatReading
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Heat.Helmholtz
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

variable {t : ℝ} {C : Labels → Array4} {v : State} {d : Point} {M N : Law}


lemma eigenspace_injective {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {T : Module.End ℝ Z}
    {n : ℕ} (o : Fields.Observation T n) (t : ℝ) :
    Function.Injective (o.read.comp (T.eigenspace t).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let S := T.eigenspace t ⊓ LinearMap.ker o.read
  have hs : ∀ w ∈ S, T w ∈ S := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff.mp hw.1]
    exact S.smul_mem t hw
  exact Subtype.ext (o.detects S hs (fun _ hw => hw.2) _ ⟨v.property,hv⟩)

theorem observe (h : Patch B U E a b A H W V) (hx : x ∈ U)
    (hc : IsPreconnected B) (ho : IsOpen B)
    (hn : ∀ᶠ z in 𝓝 (pair a b x), H z 2 ≠ 0)
    (hd : Analytic (normalized H V) (pair a b x))
    (hl : Analytic (evolution A W (normalized H V)) (pair a b x))
    (hq : RegularSymbol A H W V (pair a b x)) :
    let D := (normalized H V).coeff (pair a b x)
    let L := (evolution A W (normalized H V)).coeff (pair a b x)
    ∃ o : Fields.Observation (generator ho E) 4, ∀ v : core ho E, ∀ F : Labels → ℝ,
      ∀ hf : AnalyticAt ℝ F (pair a b x), extend B v =ᶠ[𝓝 x] F ∘ pair a b →
        o.read v = Fiber.Order.datum (equations D L).toSystem (Bivariate.atPoint hf) := by
  let D := (normalized H V).coeff (pair a b x)
  let L := (evolution A W (normalized H V)).coeff (pair a b x)
  obtain ⟨e,rep⟩ := h.realization hx hc ho
  have rows (v : core ho E) : TwoSheet.Pair (equations D L) (e.expr v)
      (e.expr (generator ho E v)) := by
    obtain ⟨F,hf,he,ef⟩ := rep v
    obtain ⟨G,hg,hk,eg⟩ := rep (generator ho E v)
    rw [ef,eg]
    exact (h.equations hx v hf he hg hk hn hd hl).elim equations_pair
  refine ⟨TwoSheet.observation e _ (resultant_eval hq) rows,?_⟩
  intro v F hf he
  change Fiber.Order.datum _ (e.expr v) = _
  obtain ⟨G,hg,hk,eg⟩ := rep v
  have heq : G =ᶠ[𝓝 (pair a b x)] F := h.recover hx
    (P := fun z => G z = F z) (hk.symm.trans he)
  rw [eg,(Bivariate.eq_iff hg hf).mpr heq]

end Flat
end Reduced
end Heat.Flows
