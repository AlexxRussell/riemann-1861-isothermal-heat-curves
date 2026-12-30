module

public import Heat.Flows.ObliqueLocalShape

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

/-- Orientation of a horizontal axis and displacement in the vertical direction. -/
structure Placement where
  a : ℝ
  d : ℝ
  t : ℝ
  unit : a^2 + d^2 = 1

variable {R : Placement}

def Placement.side (R : Placement) := level R.a R.d
def Placement.z (R : Placement) := altitude R.t

lemma normalize_direction {a d : ℝ} (hx : level a d x ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (a/s)^2 + (d/s)^2 = 1 ∧ ∀ y, level a d y = s * level (a/s) (d/s) y := by
  have hp : 0 < a^2 + d^2 := by
    by_contra! hn
    have ha : a = 0 := by nlinarith [sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a]
    exact hx (by simp [level,horizontal,ha,hd])
  have hr := Real.sqrt_pos.mpr hp
  refine ⟨_,hr,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,Real.sq_sqrt hp.le,div_self hp.ne']
  intro y
  rw [level,level,← mul_div_assoc,horizontal,horizontal]
  congr 1
  field_simp

theorem Drift.direction (h : Drift B b C D) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hx : x ∈ B) (hd : step e₁ C (pair r b x) ≠ 0) :
    ∃ (y : Point) (R : Placement) (H : ℝ → ℝ), y ∈ B ∧ R.side y ≠ 0 ∧
      AnalyticAt ℝ H (b y) ∧ ∀ᶠ z in 𝓝 y, H (b z) * R.side z = R.z z := by
  obtain ⟨U,H,α,hs,hc,_,ha,_,hm⟩ := h.reduction hg hu hx hd
  obtain ⟨y,hy⟩ := hc.nonempty
  obtain ⟨a,d,t,hn,he⟩ := hm.local_shape (branch_subset hg hm.dom hs) hy
  obtain ⟨s,_,hr,hw⟩ := normalize_direction hn
  refine ⟨y,⟨a/s,d/s,t,hr⟩,fun v => H v * s,hs hy,?_,
    (ha _ (mem_image_of_mem b hy)).mul analyticAt_const,?_⟩
  · rw [hw] at hn
    exact right_ne_zero_of_mul hn
  filter_upwards [he] with z hz
  rw [hw] at hz
  exact (mul_assoc _ _ _).trans hz

end Oblique
end Circular
end Transnormal
end Heat.Flows
