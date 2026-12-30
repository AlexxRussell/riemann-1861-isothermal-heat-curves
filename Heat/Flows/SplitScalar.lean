module

public import Heat.Flows.SplitAffineJet
public import Heat.Flows.SplitReduction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


def L (a : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  a x * deriv (deriv w) x + c * deriv w x

def time (W : ℝ → ℝ → ℝ) (t x : ℝ) := deriv (fun s => W s x) t

/-- The one-dimensional heat with diffusion coefficient a and drift c.
In particular a(x) = 4x gives the radial equations. -/
structure HeatOn (J I : Set ℝ) (a : ℝ → ℝ) (c : ℝ) (W : ℝ → ℝ → ℝ) : Prop where
  good : Good J I W
  equation : ∀ t ∈ I, ∀ x ∈ J, time W t x = L a c (W t) x

lemma Good.has_time (hw : Good J I W) (ht : t ∈ I) (hr : r ∈ J) :
    HasDerivAt (fun s => W s r) (Split.time W t r) t :=
  ((hw.time ht hr).differentiableAt (by simp)).hasDerivAt

lemma HeatOn.has_time (hw : HeatOn J I a c W) (ht : t ∈ I) (hr : r ∈ J) :
    HasDerivAt (fun s => W s r) (L a c (W t) r) t :=
  (hw.good.has_time ht hr).congr_deriv (hw.equation t ht r hr)

lemma same_equations (ho : IsOpen U) (hi : IsOpen I) (he : ∀ t ∈ I, EqOn (F t) (G t) U)
    {D : Point} {A : Labels → Point} (hf : Equations U I c d D A F) :
    Equations U I c d D A G := by
  intro t ht z hz
  have hs := (he t ht).eventuallyEq_of_mem (ho.mem_nhds hz)
  have h₁ : fderiv ℝ (G t) z = fderiv ℝ (F t) z := hs.fderiv_eq.symm
  have h₂ : normal (G t) z = normal (F t) z := by
    have hh : Hess (F t) z = Hess (G t) z := hs.fderiv.fderiv_eq
    simp only [normal,hh]
  obtain ⟨ha,hb,hc⟩ := hf t ht z hz
  rw [h₁,h₂]
  exact ⟨ha.congr_of_eventuallyEq hs.symm,hb,hc.congr_of_eventuallyEq
    ((hi.eventually_mem ht).mono fun s hs => (he s hs hz).symm)⟩

lemma separate {w v p q : ℝ → ℝ} (ho : IsOpen U)
    (he : ∀ z ∈ U, w (z 0) + z 1 * v (z 0) = p (z 0) + z 1 * q (z 0)) :
    ∀ x ∈ proj 0 U, w x = p x ∧ v x = q x := by
  rintro _ ⟨z,hz,rfl⟩
  have hv : ∀ᶠ y in 𝓝 (z 1), Function.update z 1 y ∈ U :=
    (update_analytic z 1 (z 1)).continuousAt.eventually
      (ho.eventually_mem (by simpa using hz))
  have hq : (fun y => w (z 0)+y*v (z 0)) =ᶠ[𝓝 (z 1)] fun y => p (z 0)+y*q (z 0) := by
    filter_upwards [hv] with y hy
    simpa using he _ hy
  have hd (a b : ℝ) : HasDerivAt (fun y => a + y*b) b (z 1) := by
    simpa using ((hasDerivAt_id' (z 1)).mul_const b).const_add a
  have hh := (hd _ _).unique ((hd _ _).congr_of_eventuallyEq hq)
  have h := he z hz
  rw [hh] at h
  exact ⟨add_right_cancel h,hh⟩

end Split
end Heat.Flows
