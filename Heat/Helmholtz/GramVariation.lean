module

public import Heat.Helmholtz.Proportional

@[expose] public section

/-! Two Helmholtz modes with distinct eigenvalues cannot have a
nonconstant but proportionally varying Gram matrix on an open patch. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def variation (a b : Scalar) (x : Point) := gram a b x ⨯₃ first a b x

variable {B : Set Point} {a b : Scalar} {x : Point} {μ ν : ℝ}

lemma harmonic_eigenvalue (ho : IsOpen B) (hx : x ∈ B)
    (ha : EigenOn B a μ) (hr : regular a b x)
    (hz : ∀ᶠ y in 𝓝 x, laplacian a y = 0) : μ = 0 := by
  by_contra hn
  have he : a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hx,hz] with y hy hy'
    exact (mul_eq_zero.mp ((ha.2 y hy).symm.trans hy')).resolve_left hn
  apply hr
  have hh : gradient a x = 0 := by
    rw [grad_congr he]
    funext i
    simp [gradient,coordinate]
  rw [hh,map_zero,LinearMap.zero_apply]

theorem stationary (ho : IsOpen B) (hx : x ∈ B) (ha : EigenOn B a μ)
    (hb : EigenOn B b ν) (hd : μ ≠ ν)
    (hp : ∀ᶠ y in 𝓝 x, variation a b y = 0) : first a b x = 0 := by
  by_contra hn
  have haa := Reg.eigen_analytic ho ha
  have hab := Reg.eigen_analytic ho hb
  have hr := first_regular hn
  have he : ∀ᶠ y in 𝓝 x, laplacian a y = 0 ∧ laplacian b y = 0 := by
    filter_upwards [ho.mem_nhds hx,eventually_eventually_nhds.mpr hp,
      (anaFirst (haa x hx) (hab x hx)).continuousAt.eventually_ne hn] with y hy hy' hny
    exact proportional_harmonic (haa y hy) (hab y hy) hny hy'
      ((ho.eventually_mem hy).mono fun z hz => eigen_Z_lap ho hz ha (Z_left b (haa z hz)))
      ((ho.eventually_mem hy).mono fun z hz => eigen_Z_lap ho hz hb (Z_right a (hab z hz)))
  exact hd ((harmonic_eigenvalue ho hx ha hr (he.mono fun _ h => h.1)).trans
    (harmonic_eigenvalue ho hx hb (regular_swap hr) (he.mono fun _ h => h.2)).symm)

theorem stationary_iff (ho : IsOpen B) (ha : EigenOn B a μ) (hb : EigenOn B b ν)
    (hd : μ ≠ ν) : pairRank B a b = 1 ↔ ∀ x ∈ B, variation a b x = 0 := by
  rw [pair_one_iff]
  refine ⟨fun h x hx => ?_,fun h x hx =>
    stationary ho hx ha hb hd ((ho.eventually_mem hx).mono h)⟩
  rw [variation,h x hx,map_zero]

lemma variation_regular (hv : variation a b x ≠ 0) : first a b x ≠ 0 :=
  fun he => hv (by rw [variation,he,map_zero])

lemma generic_variation (ho : IsOpen B) (hc : IsPreconnected B) (ha : EigenOn B a μ)
    (hb : EigenOn B b ν) (hd : μ ≠ ν) (hn : pairRank B a b ≠ 1) :
    Generic B (fun x => variation a b x ≠ 0) := by
  apply generic_nonzero ho hc (f:=variation a b)
  · intro x hx
    have aa := Reg.eigen_analytic ho ha x hx
    have ab := Reg.eigen_analytic ho hb x hx
    exact anaCross (anaGram aa ab) (anaFirst aa ab)
  by_contra h
  exact hn ((stationary_iff ho ha hb hd).mpr (zero_on h))

end Heat.Helmholtz.Fiber
