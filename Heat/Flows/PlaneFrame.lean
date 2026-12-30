module

public import Heat.Flows.PlaneGroup

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

namespace Planar


/-- The transverse coordinates of a parallel line field. -/
structure Plane where
  r : Point
  s : Point
  unit₁ : r ⬝ᵥ r = 1
  unit₂ : s ⬝ᵥ s = 1
  perp : r ⬝ᵥ s = 0

namespace Plane
variable (R : Plane)

def proj : Point →ₗ[ℝ] ℂ where
  toFun x := ⟨R.r ⬝ᵥ x, R.s ⬝ᵥ x⟩
  map_add' := by intros; apply Complex.ext <;> simp [dotProduct_add]
  map_smul' := by intros; apply Complex.ext <;> simp [dotProduct_smul]

lemma perp' : R.s ⬝ᵥ R.r = 0 := (dotProduct_comm _ _).trans R.perp

lemma onto : Function.Surjective R.proj := by
  intro z
  refine ⟨z.re • R.r + z.im • R.s,?_⟩
  apply Complex.ext <;> simp [proj,dotProduct_smul,dotProduct_add,R.perp,R.perp',R.unit₁,R.unit₂]

def turn (c : ℂ) : Point →ₗ[ℝ] ℂ := c • R.proj

lemma covector (k : ℂ →ₗ[ℝ] ℝ) (z : ℂ) : k z = z.re*k 1+z.im*k Complex.I := by
  have he : z.re • (1:ℂ)+z.im • Complex.I = z := by apply Complex.ext <;> simp
  calc
    k z = k (z.re • (1:ℂ)+z.im • Complex.I) := congrArg k he.symm
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

lemma pull (k : ℂ →ₗ[ℝ] ℝ) (c : ℂ) :
    waveVector (R.turn c) k = (c.re*k 1+c.im*k Complex.I) • R.r +
      (c.re*k Complex.I-c.im*k 1) • R.s := by
  apply dotProduct_eq
  intro x
  rw [waveVector_dot,covector,add_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [turn,LinearMap.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    proj,LinearMap.coe_mk,AddHom.coe_mk]
  ring

lemma length (k : ℂ →ₗ[ℝ] ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    waveVector (R.turn c) k ⬝ᵥ waveVector (R.turn c) k = (k 1)^2+(k Complex.I)^2 := by
  have he : c.re*c.re+c.im*c.im = 1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hc,one_pow]
  rw [pull]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    R.unit₁,R.unit₂,R.perp,R.perp',smul_eq_mul]
  linear_combination ((k 1)^2+(k Complex.I)^2)*he

end Plane

end Planar
end Frequencies
end Heat.Flows
