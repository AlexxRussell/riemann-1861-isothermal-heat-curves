module

public import Heat.Flows.AnalyticDerivation
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

variable (U : Region) (K : Type) [Field K] [Algebra (RingOf U) K] [IsFractionRing (RingOf U) K]

/-- One denominator is enough for any finite collection. -/
theorem clear_finite {α : Type*} [Finite α] (f : α → K) :
    ∃ b : RingOf U, embed U K b ≠ 0 ∧
      ∃ a : α → RingOf U, ∀ i, embed U K (a i) = embed U K b * f i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOf U)) f
  refine ⟨b.val,IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property,?_⟩
  have hh (i) : ∃ a : RingOf U, embed U K a = embed U K b.val * f i := by
    obtain ⟨a,ha⟩ := hb i
    exact ⟨a,ha.trans (Algebra.smul_def b.val (f i))⟩
  exact Classical.axiomOfChoice hh

include U in
theorem positive : Shift.anisotropic K := by
  intro a ha i
  obtain ⟨b,hb,f,hf⟩ := clear_finite U K a
  have hh : (f 0)^2 + (f 1)^2 + (f 2)^2 = 0 := by
    apply injective U K
    rw [map_add,map_add,map_pow,map_pow,map_pow,map_zero,hf,hf,hf]
    linear_combination (embed U K b)^2 * ha
  have hz : f i = 0 := by
    apply Subtype.ext
    funext x
    have he : (f 0).val x ^ 2 + (f 1).val x ^ 2 + (f 2).val x ^ 2 = 0 :=
      congrArg (fun v : RingOf U => v.val x) hh
    change (f i).val x = 0
    fin_cases i <;> norm_num <;> nlinarith [sq_nonneg ((f 0).val x),
      sq_nonneg ((f 1).val x),sq_nonneg ((f 2).val x)]
  exact (mul_eq_zero.mp ((hf i).symm.trans (by rw [hz,map_zero]))).resolve_left hb


theorem constants {v : K} (h : ∀ i, D U K i v = 0) :
    ∃ c : ℝ, realMap U K c = v := by
  obtain ⟨a,b,hb,he⟩ := QuotientRule.present (RingOf U) K v
  change embed U K b ≠ 0 at hb
  change embed U K a = v * embed U K b at he
  have hd (i : Fin 3) : partialD U i a * b = a * partialD U i b := by
    have hh := congrArg (D U K i) he
    rw [D_embed,Derivation.leibniz,h i,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,D_embed] at hh
    apply injective U K
    rw [map_mul,map_mul,hh,he]
    ring
  obtain ⟨x,hx⟩ := nonvanishing (show b ≠ 0 from fun hh => hb (by rw [hh,map_zero]))
  have hx' : ambient b x ≠ 0 := by rw [at_mem _ x.property]; exact hx
  let F := fun y => ambient a y / ambient b y
  have hl : ∀ᶠ y in 𝓝 (x : Point), F y = F x := by
    apply Heat.Helmholtz.constant_germ
    filter_upwards [U.dom.eventually_mem x.property,
      (analytic b _ x.property).continuousAt.eventually_ne hx'] with y hy hn
    have hy' : AnalyticAt ℝ F y := (analytic a _ hy).div (analytic b _ hy) hn
    refine ⟨hy',fun u => ?_⟩
    have hz : gradient F y = 0 := by
      funext i
      have h₁ := (partial_at' (analytic a _ hy).differentiableAt i).fun_div
        (partial_at' (analytic b _ hy).differentiableAt i) (by simpa using hn)
      have h₂ : coordinate i (ambient a) y * ambient b y =
          ambient a y * coordinate i (ambient b) y := by
        rw [at_mem b hy,at_mem a hy,←derive_apply i a ⟨y,hy⟩,←derive_apply i b ⟨y,hy⟩]
        exact congrArg (fun z : RingOf U => z.val ⟨y,hy⟩) (hd i)
      have hh := h₁.deriv
      simp only [Function.update_eq_self,h₂,sub_self,zero_div] at hh
      exact hh
    rw [Heat.Helmholtz.D_grad u hy',hz,zero_dotProduct]
  have hh : ambient a =ᶠ[𝓝 (x : Point)] fun y => F x * ambient b y := by
    filter_upwards [hl,(analytic b _ x.property).continuousAt.eventually_ne hx'] with y hy hn
    exact (div_eq_iff hn).mp hy
  have ha := (analytic a).eqOn_of_preconnected_of_eventuallyEq
    (fun y hy => analyticAt_const.mul (analytic b _ hy)) U.conn x.property hh
  have hh' : a = algebraMap ℝ (RingOf U) (F x) * b := by
    apply Subtype.ext
    funext y
    exact (at_mem a y.property).symm.trans ((ha y.property).trans
      (congrArg (F x * ·) (at_mem b y.property)))
  refine ⟨F x,mul_right_cancel₀ hb ?_⟩
  exact ((map_mul (embed U K) _ _).symm.trans
    ((congrArg (embed U K) hh'.symm).trans he))


theorem real_polynomial {P : K[X]} (hm : P.Monic) (hs : Shift.stationary (D U K) P) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.map (realMap U K) = P := by
  have hl : P ∈ Polynomial.lifts (realMap U K) := by
    apply (lifts_iff_coeff_lifts P).mpr
    intro i
    apply constants U K
    intro j
    rw [←Shift.coefficient,hs j,coeff_zero]
  obtain ⟨Q,rfl⟩ := (mem_lifts P).mp hl
  have hQ := Polynomial.monic_of_injective (realMap U K).injective hm
  exact ⟨Q,hQ,(hQ.natDegree_map _).symm,rfl⟩

end SpatialField
end Heat.Flows
