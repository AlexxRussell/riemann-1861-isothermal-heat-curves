module

public import Heat.Flows.ObliqueWedge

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

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

lemma singular_equation (h : Patch B b) (hx : x ∈ B)
    (he : ∀ y ∈ B, aligned R b y) (hl : R.lat x = 0) (hz : R.z x = 0) (i : Fin 3) :
    Heat.Helmholtz.tangent b R.rise x i • R.dir = Heat.Helmholtz.tangent b R.lat x i • (r x • Placement.up) := by
  have hf : (fun y => R.lat y * Heat.Helmholtz.tangent b R.rise y i) =ᶠ[𝓝 x]
      fun y => R.rise y * Heat.Helmholtz.tangent b R.lat y i :=
    (h.dom.eventually_mem hx).mono fun _ hy => congrFun (he _ hy) i
  have ha := R.lat_analytic x
  have hg := R.rise_analytic (h.positive _ hx)
  have hb := h.second _ hx
  have ht := grad_congr hf
  have h₁ : AnalyticAt ℝ (fun y => Heat.Helmholtz.tangent b R.rise y i) x := anaCoord (anaTangent hb hg) i
  have h₂ : AnalyticAt ℝ (fun y => Heat.Helmholtz.tangent b R.lat y i) x := anaCoord (anaTangent hb ha) i
  have h₀ : R.rise x = 0 := by rw [Placement.rise,hz,mul_zero]
  rw [grad_mul ha.differentiableAt h₁.differentiableAt,
    grad_mul hg.differentiableAt h₂.differentiableAt,hl,h₀,zero_smul,zero_smul,add_zero,add_zero,
    R.lat_grad,R.rise_grad (h.positive _ hx) hz] at ht
  exact ht

lemma avoid (h : Patch B b) (hx : x ∈ B) (he : ∀ y ∈ B, aligned R b y)
    (hl : R.lat x = 0) (hz : R.z x = 0) : False := by
  have hh := singular_equation h hx he hl hz
  have hv : Heat.Helmholtz.tangent b R.rise x = 0 := by
    funext i
    have hf := congrArg (fun v : Point => R.dir ⬝ᵥ v) (hh i)
    simpa only [Pi.zero_apply,dotProduct_smul,R.dir_unit,R.perpendicular,smul_eq_mul,mul_zero,mul_one] using hf
  have hu : Heat.Helmholtz.tangent b R.lat x = 0 := by
    funext i
    have hf := congrFun (hh i) 2
    simpa [Placement.dir,Placement.up,(h.positive _ hx).ne'] using hf.symm
  have hb : gradient b x ≠ 0 := by
    intro hk
    exact h.reg _ hx (by rw [hk,map_zero])
  obtain ⟨j,hj⟩ := Heat.Helmholtz.parallel hv hb
  obtain ⟨k,hk⟩ := Heat.Helmholtz.parallel hu hb
  rw [R.rise_grad (h.positive _ hx) hz] at hj
  rw [R.lat_grad] at hk
  have hj' : j ≠ 0 := by
    intro hh'
    have h₂ := congrFun hj 2
    simp [Placement.up,hh',(h.positive _ hx).ne'] at h₂
  have hd := congrArg (fun w : Point => R.dir ⬝ᵥ w) hj
  simp only [dotProduct_smul,R.perpendicular,smul_eq_mul,mul_zero] at hd
  have hs := (mul_eq_zero.mp hd.symm).resolve_left hj'
  have hm := congrArg (fun w : Point => R.dir ⬝ᵥ w) hk
  simp [dotProduct_smul,R.dir_unit,hs] at hm

end Oblique
end Circular
end Transnormal
end Heat.Flows
