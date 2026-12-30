module

public import Heat.Helmholtz.Lower
public import Heat.Helmholtz.Continuation

@[expose] public section

/-! The three vanishing tests give upper bounds on the whole connected-arc
rank, even when the first and second tests vanish on a proper sublocus. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RegularArc

variable {a b : Scalar} {B : Set Point} {p x : Point}
    (H : RegularArc a b B p)

include H

lemma gram_analytic (hx : x ∈ arc a b B p) : AnalyticAt ℝ (gram a b) x :=
  anaGram (H.at_left hx) (H.at_right hx)

lemma fixed_direction {A : Point → Point}
    (ha : AnalyticOnNhd ℝ A (arc a b B p)) (hx : x ∈ arc a b B p) (hne : A x ≠ 0)
    (hd : ∀ y ∈ arc a b B p, A y ⨯₃ Z a b A y = 0) :
    ∀ᶠ y in 𝓝[arc a b B p] x, ∃ r : ℝ, r ≠ 0 ∧ A y = r • A x := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, A x i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hm : ∀ᶠ y in 𝓝[arc a b B p] x, A y i ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((anaCoord (ha x hx) i).continuousAt.eventually_ne hi)
  have hr (j : Fin 3) : ∀ᶠ y in 𝓝[arc a b B p] x, A y j / A y i = A x j / A x i := by
    apply H.local_constant (f := fun y => A y j / A y i) hx
    filter_upwards [hm,self_mem_nhdsWithin] with y hy hy'
    have hA := ha _ hy'
    refine ⟨(anaCoord hA j).div (anaCoord hA i) hy, ?_⟩
    rw [Z_ratio _ _ hA hy j]
    obtain ⟨r, h⟩ := parallel (hd y hy') (fun h => hy (congrFun h i))
    simp only [h, Pi.smul_apply, smul_eq_mul]
    ring
  filter_upwards [hm,eventually_all.mpr hr] with y hy h
  refine ⟨A y i / A x i, div_ne_zero hy hi, funext fun j => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,
    (div_eq_div_iff hy hi).mp (h j),mul_comm]

lemma Gram_relation (hx : x ∈ arc a b B p) (n : Point)
    (h : ∀ᶠ y in 𝓝[arc a b B p] x, n ⬝ᵥ first a b y = 0) :
    ∀ y ∈ arc a b B p, n ⬝ᵥ gram a b y = n ⬝ᵥ gram a b x := by
  have hf : AnalyticOnNhd ℝ (fun y => n ⬝ᵥ gram a b y) (arc a b B p) :=
    fun _ hy => anaDot (A := fun _ => n) analyticAt_const (H.gram_analytic hy)
  apply H.continue_eq hf hx
  apply H.local_constant hx
  filter_upwards [h,self_mem_nhdsWithin] with y hy hy'
  exact ⟨hf y hy', (Z_dot a b (H.gram_analytic hy') n).trans hy⟩

theorem rank_one (h : ∀ y ∈ arc a b B p, first a b y = 0) :
    arcRank a b B p = 1 := by
  have he (v : Point) := H.Gram_relation (mem_arc a b H.base) v
    (eventually_nhdsWithin_of_forall fun y hy => by rw [h y hy,dotProduct_zero])
  apply rankOn_one
  intro x hx y hy
  apply dotProduct_eq
  intro v
  rw [dotProduct_comm,he v x hx,← he v y hy,dotProduct_comm]

theorem rank_le_two (h : ∀ y ∈ arc a b B p, wedge a b y = 0) :
    arcRank a b B p ≤ 2 := by
  by_cases hn : ∀ y ∈ arc a b B p, first a b y = 0
  · rw [H.rank_one hn]
    decide
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  have hf : AnalyticOnNhd ℝ (first a b) (arc a b B p) :=
    fun _ hy => anaFirst (H.at_left hy) (H.at_right hy)
  have hh := H.fixed_direction hf hx hne h
  apply rankOn_le_two hx hne
  intro y hy
  apply parallel _ hne
  apply dotProduct_eq
  intro v
  have he := H.Gram_relation hx (v ⨯₃ first a b x) (by
    filter_upwards [hh] with z hz
    obtain ⟨r,_,hr⟩ := hz
    rw [hr,dotProduct_smul,dotProduct_comm,dot_cross_self,smul_zero]) y hy
  rw [zero_dotProduct, dotProduct_comm, triple_product_permutation, triple_product_permutation,
    dotProduct_comm, dotProduct_sub, he, sub_self]

theorem rank_le_three (h : ∀ y ∈ arc a b B p, volume a b y = 0) :
    arcRank a b B p ≤ 3 := by
  by_cases hn : ∀ y ∈ arc a b B p, wedge a b y = 0
  · exact (H.rank_le_two hn).trans (by decide)
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  have hf : AnalyticOnNhd ℝ (wedge a b) (arc a b B p) :=
    fun _ hy => anaWedge (H.at_left hy) (H.at_right hy)
  have hh := H.fixed_direction hf hx hne
    (fun y hy => wedge_parallel (H.at_left hy) (H.at_right hy) (h y hy))
  apply rankOn_le_three hx hne
  apply H.Gram_relation hx
  filter_upwards [hh] with z hz
  obtain ⟨r,hr,hz⟩ := hz
  have h₀ : wedge a b z ⬝ᵥ first a b z = 0 := by rw [dotProduct_comm,wedge,dot_self_cross]
  rw [hz,smul_dotProduct,smul_eq_mul] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left hr

end RegularArc

end Heat.Helmholtz
