module

public import Heat.Helmholtz.LineCounts

@[expose] public section

/-! Twelve fixed real linear readings separate all permissible fourth jets over a regular three-jet. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber (Scaled)

variable {p u v t : Point} {q : ℝ} {n : ℕ} {a b : germs p}
  {H V : Fin 3 → germs p} {A : Fin 3 × Fin 3 → germs p}

abbrev Coords := (Fin 3 → ℝ) × ℝ × ℂ × ℂ × ℝ × ℂ × ℝ

theorem dim_coords : Module.finrank ℝ Coords = 12 := by
  simp [Coords,Module.finrank_prod]

def fourth (t : Point) (H : Fin 3 → germs p) := shift t (shift t (shift t (shift t H)))

def read (u v t : Point) (A : Fin 3 × Fin 3 → germs p) (H : Fin 3 → germs p) : Coords :=
  let H₁ := shift t H
  let H₂ := shift t H₁
  let H₃ := shift t H₂
  (evaluate p ∘ fourth t H,
    (signal u v (W₀ u v A) 0 H₃).im,signal u v (W₁ u v A) 0 H₃,signal u v (W₂ u v A) 0 H₃,
    (signal u v (W₁ u v A) 1 H₂).im,signal u v (W₂ u v A) 1 H₂,
    (signal u v (W₂ u v A) 2 H₁).im)

theorem read_zero (h : Scaled u v t q) (hd : Layer 3 H)
    (hv : along u v (ev ∘ V) ≠ 0) (hp : transverse u v a b)
    (h₀ : E₀ (tensor (row a b) V) H ∈ vanish p 3)
    (h₁ : E₁ (tensor (row a b) V) H ∈ vanish p 2)
    (h₂ : E₂ (tensor (row a b) V) H ∈ vanish p 1)
    (hz : read u v t (tensor (row a b) V) H = 0) :
    ∀ i, H i ∈ vanish p 4 := by
  let M := tensor (row a b) V
  have d₁ := hd.next t
  have d₂ := d₁.next t
  have d₃ := d₂.next t
  have e₀ := shift_zero t hd.van h₀
  have e₁ := shift_one t hd.van (M := M) h₁
  have e₂ := shift_two t hd.van (M := M) h₂
  have f₀ := shift_zero t d₁.van e₀
  have f₁ := shift_one t d₁.van e₁
  have g₀ := shift_zero t d₂.van f₀
  have z₄ : ∀ i, fourth t H i ∈ vanish p 0 :=
    fun i => zero_jet.mpr (congrFun (congrArg Prod.fst hz) i)
  have s₃ := d₃.data z₄
  have z₃ := low_raise h s₃ hv hp (last_zero h s₃ g₀ (congrArg (fun z : Coords => z.2.1) hz))
    (congrArg (fun z : Coords => z.2.2.1) hz) (congrArg (fun z : Coords => z.2.2.2.1) hz)
  have s₂ := d₂.data z₃
  have z₂ := low_raise h s₂ hv hp (full_zero h s₂ f₀)
    (last_one h s₂ f₁ (congrArg (fun z : Coords => z.2.2.2.2.1) hz))
    (congrArg (fun z : Coords => z.2.2.2.2.2.1) hz)
  have s₁ := d₁.data z₂
  have z₁ := low_raise h s₁ hv hp (full_zero h s₁ e₀) (full_one h s₁ e₁)
    (last_two h s₁ e₂ (congrArg (fun z : Coords => z.2.2.2.2.2.2) hz))
  exact raise_order (n := 0) h (hd.data z₁) h₀ h₁ h₂ hv hp

end Heat.Helmholtz.Line
