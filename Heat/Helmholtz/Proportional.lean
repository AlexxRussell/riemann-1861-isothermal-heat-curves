module

public import Heat.Helmholtz.GramLift

@[expose] public section

/-! Proportional vertical variation of the Gram matrix can persist
on an open patch with basic Laplacians only in the harmonic case,
provided the variation is noncritical. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {a b f : Scalar} {V G : Field3} {x : Point}

lemma Basic.sqrt (h : Basic V x f) (hn : f x ≠ 0) : Basic V x (fun y => √(f y)) := by
  refine ⟨anaSqrt h.ana hn,?_⟩
  filter_upwards [h.near,h.ana.continuousAt.eventually_ne hn] with y hy hy'
  change D (V y) (fun z => √(f z)) y = 0
  rw [D_sqrt _ hy.ana hy',show D (V y) f y = 0 from hy.zero,zero_div]

lemma anaLap (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (laplacian f) x := by
  have ha (i : Fin 3) := anaCoord (anaD (anaGrad hf) (axis i)) i
  exact ((ha 0).add (ha 1)).add (ha 2) |>.congr
    (hf.eventually_analyticAt.mono fun _ hy => (lap_trace hy).symm)

lemma fixed_ratio (a b : Scalar) (ha : AnalyticAt ℝ G x)
    (hp : G x ⨯₃ Z a b G x = 0) {i : Fin 3} (hi : G x i ≠ 0) (j : Fin 3) :
    Z a b (ratio G i j) x = 0 := by
  obtain ⟨r,hr⟩ := parallel hp (fun h => hi (by rw [h]; rfl))
  unfold ratio
  rw [Z_ratio a b ha hi,hr,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

lemma first_nonzero (h : Submersion a b x)
    (hp : gram a b x ⨯₃ first a b x = 0) (hn : first a b x ≠ 0) :
    first a b x 0 ≠ 0 := by
  have h0 := (gram_pos h.reg).ne'
  obtain ⟨r,hr⟩ := parallel hp (fun he => h0 (by rw [he]; rfl))
  rw [hr,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (fun he => hn (by rw [hr,he,zero_smul])) h0

lemma speed (h : Submersion a b x) (hn : first a b x 0 ≠ 0) :
    adv (triad a b).V (triad a b).s x ≠ 0 := by
  rw [adv_triad]
  apply mul_ne_zero (div_ne_zero h.frame.ne (width_pos h.reg).ne')
  change D (tangent a b x) (fun y => (gram a b y 0)⁻¹) x ≠ 0
  rw [D_inv _ (anaCoord h.aG 0) (gram_pos h.reg).ne']
  exact div_ne_zero (neg_ne_zero.mpr ((Z_coord a b h.aG 0).trans_ne hn))
    (pow_ne_zero _ (gram_pos h.reg).ne')

lemma Submersion.basic_ratio (h : Submersion a b x)
    (hp : ∀ᶠ y in 𝓝 x, gram a b y ⨯₃ first a b y = 0) (j : Fin 3) :
    Basic (triad a b).V x (ratio (gram a b) 0 j) := by
  apply Submersion.basic (h.aRatio j)
  filter_upwards [hp,h.near] with y hyp hy
  exact fixed_ratio a b hy.aG hyp (gram_pos hy.reg).ne' j

/-- In a regular germ of two analytic functions with basic Laplacians,
if the Gram matrix changes by pure scaling along the fibres and the
scale has nonzero first variation, then both Laplacians vanish. -/
theorem proportional_harmonic (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hn : first a b x ≠ 0) (hp : ∀ᶠ y in 𝓝 x, gram a b y ⨯₃ first a b y = 0)
    (h₁ : ∀ᶠ y in 𝓝 x, Z a b (laplacian a) y = 0)
    (h₂ : ∀ᶠ y in 𝓝 x, Z a b (laplacian b) y = 0) :
    laplacian a x = 0 ∧ laplacian b x = 0 := by
  have h : Submersion a b x := ⟨ha,hb,first_regular hn⟩
  have hu := h.basic_ratio hp 1
  have hv := ((h.basic_ratio hp 2).sub (hu.mul hu)).sqrt (spread_pos h.reg).ne'
  exact (h.labels hu hv).adapted.harmonic (speed h (first_nonzero h hp.self_of_nhds hn))
    (Submersion.basic (anaLap ha) h₁) (Submersion.basic (anaLap hb) h₂)

end Heat.Helmholtz.Fiber
