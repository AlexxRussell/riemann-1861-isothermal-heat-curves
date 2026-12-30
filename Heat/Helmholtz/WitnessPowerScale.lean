module

public import Heat.Helmholtz.WitnessPowerCriterion

@[expose] public section

/-! Weighted leading coefficients along the parabola x = z², y = 0. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

def path (t : ℝ) : Point := ![(t⁻¹)^2,0,t⁻¹]

def Lead (n : ℕ) (f : Scalar) (a : ℝ) :=
  Tendsto (fun t : ℝ => t^n * f (path t)) (𝓝[>] 0) (𝓝 a)

namespace Lead

variable {m n : ℕ} {a b : ℝ}

lemma change (h : Lead m f a) (e : a = b) : Lead m f b := e ▸ h

lemma cast (h : Lead m f a) (e : m = n) : Lead n f a := e ▸ h

lemma const (a : ℝ) : Lead 0 (fun _ => a) a := by
  simp [Lead]

lemma add (h : Lead m f a) (k : Lead m g b) : Lead m (fun p => f p + g p) (a+b) := by
  simpa only [Lead,mul_add] using Tendsto.add h k

lemma sub (h : Lead m f a) (k : Lead m g b) : Lead m (fun p => f p - g p) (a-b) := by
  simpa only [Lead,mul_sub] using Tendsto.sub h k

lemma mul (h : Lead m f a) (k : Lead n g b) : Lead (m+n) (fun p => f p * g p) (a*b) := by
  apply (Tendsto.mul h k).congr'
  exact Eventually.of_forall fun _ => by dsimp;rw [pow_add];ring

lemma times (h : Lead m f a) (c : ℝ) : Lead m (fun p => c * f p) (c*a) := by
  simpa only [zero_add] using (const c).mul h

lemma pow (h : Lead m f a) (n : ℕ) : Lead (m*n) (fun p => f p ^ n) (a^n) := by
  apply (Tendsto.pow h n).congr'
  exact Eventually.of_forall fun _ => by dsimp;rw [pow_mul,mul_pow]

lemma up (h : Lead m f a) (hm : m < n) : Lead n f 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₀ := ht.pow (n-m)
  rw [zero_pow (Nat.sub_ne_zero_of_lt hm)] at h₀
  have hx := h₀.mul h
  rw [zero_mul] at hx
  apply hx.congr'
  exact Eventually.of_forall fun t => by dsimp;rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hm.le]

lemma z : Lead 1 (fun p => p 2) 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have h : t ≠ (0:ℝ) := ne_of_gt ht
  simp [path,h]

lemma xx : Lead 2 (fun p => p 0) 1 := by
  have h := z.pow 2
  exact h.change (one_pow _)

lemma nonzero (h : Lead m f a) (ha : a ≠ 0) : ∃ p ∈ plane, f p ≠ 0 := by
  by_contra! he
  apply ha
  apply tendsto_nhds_unique h
  have hz (t : ℝ) : f (path t) = 0 := he _ (show path t ∈ plane from rfl)
  simp only [hz,mul_zero]
  exact tendsto_const_nhds

end Lead

end Power

end Heat.Helmholtz.Witness
