module

public import Heat.Helmholtz.DistancePair
public import Heat.Helmholtz.WideWaveGlobal

@[expose] public section

/-! A fixed shear is unique at Gram rank three, including the exceptional reversed ordering. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Fiber.Envelope (shear)
open MixedWave (Stationary)
variable {B : Set Point} {a b c : Scalar} {μ ν σ d r s : ℝ}

lemma wedge_shape (ho : IsOpen B) (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (h : Stationary B (shear a b r) b) (x : Point) (hx : x ∈ B) :
    wedge a b x = wedge a b x 0 • Cylinder.direction r := by
  have he (y) (hy : y ∈ B) : Cylinder.direction r ⬝ᵥ Helmholtz.first a b y = 0 :=
    (WideWave.speed_at (ha _ hy) (hb _ hy) _).symm.trans (h _ hy)
  apply Cylinder.fixed_cross (he x hx)
  rw [Helmholtz.second,←Z_dot _ _ (anaFirst (ha _ hx) (hb _ hx))]
  have hh : (fun y => Cylinder.direction r ⬝ᵥ Helmholtz.first a b y) =ᶠ[𝓝 x] fun _ => 0 :=
    (ho.eventually_mem hx).mono he
  exact (D_congr (tangent a b x) hh).trans (D_const _ _ _)

lemma pivot {W : Point} (h : W = W 0 • Cylinder.direction r) (hn : W ≠ 0) :
    W 0 ≠ 0 := fun he => hn (by rw [h,he,zero_smul])

lemma single (ho : IsOpen B) (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (hr : pairRank B a b = 3) (h : Stationary B (shear a b r) b)
    (k : Stationary B (shear a b s) b) : r = s := by
  obtain ⟨x,hx,hw⟩ := (Fiber.rank_three_data hr).2
  have hh := wedge_shape ho ha hb h x hx
  have hk := wedge_shape ho ha hb k x hx
  have he := congrFun (hh.symm.trans hk) 1
  change wedge a b x 0 * (2*r) = wedge a b x 0 * (2*s) at he
  exact mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ (pivot hh hw) he)

lemma exclusive (ho : IsOpen B) (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (hr : pairRank B a b = 3) (h : Stationary B (shear a b r) b) :
    ¬ Stationary B (shear b a 0) a := by
  intro k
  obtain ⟨x,hx,hw⟩ := (Fiber.rank_three_data hr).2
  apply pivot (wedge_shape ho ha hb h x hx) hw
  have he := congrFun (wedge_shape ho hb ha k x hx) 2
  simpa [Fiber.Singular.wedge_swap (ha x hx) (hb x hx),Cylinder.direction] using he

end ConstantMode

end Heat.Helmholtz.Rational
