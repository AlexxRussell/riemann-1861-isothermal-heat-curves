module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Bessel

@[expose] public section

/-! Uniqueness of the regular solution of a singular Euler equation. The
Wronskian is constant away from zero and vanishes at zero. Uniqueness for a
nonsingular linear system continues proportionality across any Bessel zeros. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Set Filter MeasureTheory
open scoped Topology NNReal

structure RadialSystem (R : ℝ) (L F G : ℝ → ℂ) : Prop where
  atZero : ContinuousAt F 0
  regular : ContinuousAt G 0
  base : G 0 = 0
  first : ∀ r ∈ Ioo 0 R, HasDerivAt F (G r / (r:ℂ)) r
  second : ∀ r ∈ Ioo 0 R, HasDerivAt G (L r * F r / (r:ℂ)) r

namespace RadialSystem

variable {R r s a b : ℝ} {L F G U V : ℝ → ℂ}

lemma wronskian (p : RadialSystem R L F G) (q : RadialSystem R L U V)
    (hr : r ∈ Ioo 0 R) : G r * U r = F r * V r := by
  let W : ℝ → ℂ := fun t => G t * U t - F t * V t
  have hd (t) (ht : t ∈ Ioo 0 R) : HasDerivAt W 0 t := by
    apply (((p.second t ht).mul (q.first t ht)).sub
      ((p.first t ht).mul (q.second t ht))).congr_deriv
    ring
  have he : W =ᶠ[𝓝[>] 0] fun _ => W r := by
    filter_upwards [Ioo_mem_nhdsGT (hr.1.trans hr.2)] with t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ h => (hd _ h).differentiableAt.differentiableWithinAt)
      (fun _ h => (hd _ h).deriv) ht hr
  have hc : ContinuousAt W 0 := (p.regular.mul q.atZero).sub (p.atZero.mul q.regular)
  have hh := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' he.symm)
  apply sub_eq_zero.mp
  change W r = 0
  rw [← hh]
  simp [W,p.base,q.base]

def rhs (L : ℝ → ℂ) (t : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (y.2 / (t:ℂ), L t * y.1 / (t:ℂ))

lemma bound (hc : Continuous L) (ha : 0 < a) (b : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Ioo a b, LipschitzWith K (rhs L t) := by
  let W : ℝ → ℂ × ℂ := fun t => ((t:ℂ)⁻¹,L t / (t:ℂ))
  have hw : ContinuousOn W (Icc a b) := by
    intro t ht
    have hn : (t:ℂ) ≠ 0 := by exact_mod_cast (ha.trans_le ht.1).ne'
    exact ((Complex.continuous_ofReal.continuousAt.inv₀ hn).prodMk
      (hc.continuousAt.div Complex.continuous_ofReal.continuousAt hn)).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ⟨K.toNNReal,fun t ht => LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have h : max ‖(t:ℂ)⁻¹‖ ‖L t / (t:ℂ)‖ ≤ (K.toNNReal:ℝ) :=
    (hK t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal _)
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]
  apply max_le
  · change ‖x.2 / (t:ℂ) - y.2 / (t:ℂ)‖ ≤ _
    rw [← sub_div,div_eq_inv_mul,norm_mul]
    exact mul_le_mul (max_le_iff.mp h).1 (norm_snd_le (x-y)) (norm_nonneg _) (by positivity)
  change ‖L t * x.1 / (t:ℂ) - L t * y.1 / (t:ℂ)‖ ≤ _
  rw [← sub_div,← mul_sub,show L t * (x.1-y.1) / (t:ℂ) =
    (L t / (t:ℂ)) * (x.1-y.1) by ring,norm_mul]
  exact mul_le_mul (max_le_iff.mp h).2 (norm_fst_le (x-y)) (norm_nonneg _) (by positivity)

lemma unique (p : RadialSystem R L F G) (q : RadialSystem R L U V)
    (hc : Continuous L) (hs : s ∈ Ioo 0 R) (he : F s = U s) (hh : G s = V s)
    (hr : r ∈ Ioo 0 R) : F r = U r := by
  obtain ⟨a,ha,hl⟩ := exists_between (lt_min hr.1 hs.1)
  obtain ⟨b,hu,hb⟩ := exists_between (max_lt hr.2 hs.2)
  obtain ⟨K,hK⟩ := bound hc ha b
  have hi : Ioo a b ⊆ Ioo 0 R := Ioo_subset_Ioo ha.le hb.le
  have hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (rhs L t) univ :=
    fun t ht => (hK t ht).lipschitzOnWith
  have hsol {A B : ℝ → ℂ} (m : RadialSystem R L A B) :
      ∀ t ∈ Ioo a b, HasDerivAt (fun t => (A t,B t)) (rhs L t (A t,B t)) t ∧
        (A t,B t) ∈ (univ : Set (ℂ × ℂ)) :=
    fun t ht => ⟨(m.first _ (hi ht)).prodMk (m.second _ (hi ht)),mem_univ _⟩
  have hs' : s ∈ Ioo a b := ⟨(lt_min_iff.mp hl).2,(max_lt_iff.mp hu).2⟩
  have hr' : r ∈ Ioo a b := ⟨(lt_min_iff.mp hl).1,(max_lt_iff.mp hu).1⟩
  exact congrArg Prod.fst (ODE_solution_unique_of_mem_Ioo hv hs' (hsol p) (hsol q)
    (Prod.ext he hh) hr')

lemma scale (q : RadialSystem R L U V) (c : ℂ) :
    RadialSystem R L (fun r => c * U r) (fun r => c * V r) := by
  refine ⟨q.atZero.const_mul c,q.regular.const_mul c,by rw [q.base,mul_zero],?_,?_⟩
  · intro t ht
    exact ((q.first _ ht).const_mul c).congr_deriv (by ring)
  intro t ht
  exact ((q.second _ ht).const_mul c).congr_deriv (by ring)

theorem proportional (p : RadialSystem R L F G) (q : RadialSystem R L U V)
    (hR : 0 < R) (hc : Continuous L) (hn : ∀ᶠ r in 𝓝[>] 0, U r ≠ 0) :
    ∃ c : ℂ, ∀ r ∈ Ico 0 R, F r = c * U r := by
  obtain ⟨s,hs,hu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hR)).and hn).exists
  let c := F s / U s
  have he : F s = c * U s := (div_mul_cancel₀ _ hu).symm
  have hh : G s = c * V s := by
    apply mul_right_cancel₀ hu
    rw [wronskian p q hs]
    exact (by unfold c; field_simp)
  have hEq (t) (ht : t ∈ Ioo 0 R) : F t = c * U t :=
    unique p (scale q c) hc hs he hh ht
  refine ⟨c,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with hz|hz
  · subst t
    have hf : F =ᶠ[𝓝[>] 0] fun s => c * U s := by
      filter_upwards [Ioo_mem_nhdsGT hR] using hEq
    exact tendsto_nhds_unique (p.atZero.tendsto.mono_left nhdsWithin_le_nhds)
      (((q.atZero.const_mul c).tendsto.mono_left nhdsWithin_le_nhds).congr' hf.symm)
  exact hEq _ ⟨hz,ht.2⟩

end RadialSystem

end Heat.Helmholtz.Cyl
