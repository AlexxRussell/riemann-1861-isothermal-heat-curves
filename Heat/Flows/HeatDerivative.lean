module

public import Heat.Flows.HeatLag

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open MeasureTheory
variable {v j : ℝ → Scalar} {p : Point} {δ s : ℝ} {K L : Set Point}

def integrand (v j : ℝ → Scalar) (x : Point) (s : ℝ) (y : Point) :=
  s/2 * (v s y * laplacian (kernel x s) y - j s y * kernel x s y)

lemma integrand_joint (x : Point) (h : Localized v j p δ K L) {r : ℝ} (hr : 0 < r) :
    joint (Icc r δ) (integrand v j x) := by
  intro t ht y
  have ht' : t ∈ Icc 0 δ := ⟨hr.le.trans ht.1,ht.2⟩
  have hn : (t,y).1 ≠ 0 := (hr.trans_le ht.1).ne'
  have hv : ContinuousAt (fun z : ℝ × Point => v z.1 z.2) (t,y) := h.cv t ht' y
  have hj : ContinuousAt (fun z : ℝ × Point => j z.1 z.2) (t,y) := h.cj t ht' y
  have hk : ContinuousAt (fun z : ℝ × Point => kernel x z.1 z.2) (t,y) := by
    unfold kernel rate squareDist
    fun_prop (disch := positivity)
  have hl : ContinuousAt (fun z : ℝ × Point => laplacian (kernel x z.1) z.2) (t,y) := by
    simp_rw [lap_kernel]
    unfold rate squareDist
    fun_prop (disch := positivity)
  exact (continuousAt_fst.div_const 2).mul ((hv.mul hl).sub (hj.mul hk))

lemma Localized.average_deriv (h : Localized v j p δ K L) (x : Point) (hs : s ∈ Ioo 0 δ) :
    HasDerivAt (average v x) (∫ y, integrand v j x s y) s := by
  let J := Icc (s/2) δ
  have hm : J ∈ 𝓝 s := Icc_mem_nhds (half_lt_self hs.1) hs.2
  have hh (t) (ht : t ∈ J) : t ∈ Icc 0 δ := ⟨(half_pos hs.1).le.trans ht.1,ht.2⟩
  apply compact_derivative (F := fun t y => v t y * kernel x t y) h.outer isCompact_Icc hm
    (fun t ht => (h.smooth t (hh t ht)).continuous.mul (kernel_smooth x t).continuous)
    (integrand_joint x h (half_pos hs.1))
  · intro t ht y hy
    obtain ⟨hv,hj⟩ := h.outside t (hh t ht) y hy
    simp [integrand,hv,hj]
  intro t ht y
  have hp : 0 < t := (half_pos hs.1).trans_le ht.1
  exact ((h.deriv t (hh t ht) y).fun_mul (kernel_time x y hp)).congr_deriv (by
    unfold integrand
    ring)

def flowDerivative (v j : ℝ → Scalar) (x : Point) (s : ℝ) :=
  ∫ y, (1/2 : ℝ) * (defect v j s y * weight s (squareDist x y))

lemma Localized.derivative (h : Localized v j p δ K L) (x : Point) (hs : s ∈ Ioo 0 δ) :
    HasDerivAt (average v x) (flowDerivative v j x s) s := by
  have ht : s ∈ Icc 0 δ := Ioo_subset_Icc_self hs
  have hv := h.smooth s ht
  have hc : HasCompactSupport (v s) := HasCompactSupport.of_support_subset_isCompact
    h.outer (fun y hy => by_contra fun he => hy (h.outside s ht y he).1)
  have hj : HasCompactSupport (j s) := HasCompactSupport.of_support_subset_isCompact
    h.outer (fun y hy => by_contra fun he => hy (h.outside s ht y he).2)
  have hk := kernel_smooth x s
  have h₁ := product_int hv.continuous (lap_cont hk) hc
  have h₂ := product_int (h.cj.slice ht) hk.continuous hj
  have h₃ := product_int (lap_cont hv) hk.continuous (lap_support hv hc)
  apply (h.average_deriv x hs).congr_deriv
  unfold integrand flowDerivative
  rw [integral_const_mul,integral_sub h₁ h₂,← green hv hc hk,← integral_sub h₃ h₂,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← weight_eq,defect]
  ring

end Thermal
end Heat.Flows
