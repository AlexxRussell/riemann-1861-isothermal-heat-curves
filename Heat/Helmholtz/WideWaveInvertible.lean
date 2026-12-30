module

public import Heat.Helmholtz.WideWaveDeterminant

@[expose] public section

/-! An invertible Gram normal at a point of nonproportional Gram variation makes the sixth-order tests effective. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ r : ℝ}
open Line (pack)
variable {w : Direction} {α β γ δ t : ℝ}

open Helmholtz.Symbol (deviation detecting_direction tangent_zero)

lemma invertible (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hw : wedge a b p ≠ 0)
    (hv : Helmholtz.volume a b p = 0) (hn : deviation a b p ≠ 0) (hi : disc (wedge a b p) ≠ 0) :
    Clear (Null.atPoint ha) (Null.atPoint hb) := by
  obtain ⟨u₀,_,k,_,hℓ,_,he⟩ := detecting_direction ha hb hn
  obtain ⟨hu,hv'⟩ := tangent_zero ha hb k
  obtain ⟨t,ht⟩ := changes ha hb hw hv u₀ k
  have hr := response_det (grad_reads ha hu u₀) (grad_reads hb hv' u₀) ht
  apply clear_of_cubic ha hb (first_regular (wedge_first hw))
  apply cubic_ne (Conic.isotropic_ray hℓ)
  intro hz
  unfold first second at hz
  rw [hz,Complex.zero_im] at hr
  have hg : point (Ray.minor (Null.atPoint ha) (Null.atPoint hb)) = wedge a b p := by
    rw [at_minor ha hb]
    rfl
  rw [hg] at hr
  apply he
  have hh := (mul_eq_zero.mp hr.symm).resolve_left hi
  linarith

lemma skew_generic (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ht : Triple B₀ a b c μ ν σ) (hr : pairRank B₀ a b = 3) :
    Generic B₀ (fun x => deviation a b x ≠ 0) := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hd : AnalyticOnNhd ℝ (deviation a b) B₀ := fun x hx =>
    anaCross (anaGram (ha _ hx) (hb _ hx)) (anaFirst (ha _ hx) (hb _ hx))
  apply generic_nonzero ho hc hd
  by_contra hz
  obtain ⟨z,hz',hw⟩ := (Fiber.rank_three_data hr).2
  have he : deviation a b =ᶠ[𝓝 z] fun _ => 0 := (ho.eventually_mem hz').mono (zero_on hz)
  have hs : Flows.gram a b z ⨯₃ Helmholtz.second a b z = 0 := by
    have h₁ := Z_cross a b (anaGram (ha _ hz') (hb _ hz')) (anaFirst (ha _ hz') (hb _ hz'))
    change D (tangent a b z) (deviation a b) z =
      Helmholtz.first a b z ⨯₃ Helmholtz.first a b z +
        Flows.gram a b z ⨯₃ Helmholtz.second a b z at h₁
    rw [D_congr _ he,D_const,cross_self,zero_add] at h₁
    exact h₁.symm
  have hg : Flows.gram a b z ≠ 0 := by
    intro h
    have hh : gradient a z ⬝ᵥ gradient a z = 0 := congrFun h 0
    exact first_regular (wedge_first hw) (by
      rw [dotProduct_self_eq_zero.mp hh,map_zero,LinearMap.zero_apply])
  obtain ⟨s,hs⟩ := Helmholtz.parallel hs hg
  obtain ⟨r,hr⟩ := Helmholtz.parallel (he.eq_of_nhds) hg
  exact hw (by simp [wedge,hr,hs,cross_self])

end WideWave

end Heat.Helmholtz.Rational
