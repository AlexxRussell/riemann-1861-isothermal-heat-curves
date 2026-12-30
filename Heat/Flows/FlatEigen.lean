module

public import Heat.Flows.FlatSpatial
public import Heat.Flows.FlatProfile
public import Heat.Helmholtz.Lift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Heat.Helmholtz
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

variable {t : ℝ}

lemma labels (h : LineChart B a b A H W V) (hx : x ∈ B) : AnalyticAt ℝ (pair a b) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact h.first _ hx
  · exact h.second _ hx

lemma scalar_lap (h : LineChart B a b A H W V) (hx : x ∈ B)
    (hn : H (pair a b x) 2 ≠ 0)
    (hf : Equations (normalized H V) (evolution A W (normalized H V)) t F (pair a b x)) :
    laplacian (F ∘ pair a b) x = t * (F ∘ pair a b) x := by
  obtain ⟨r,hr⟩ := h.image _ hx
  have hc : ContDiffAt ℝ 2 F (pair a b x) := hf.smooth 2
  rw [h.expression hx hc Filter.EventuallyEq.rfl hr,transverse_eq hc hn hf.transverse,
    mul_zero,add_zero,evolution_eq hc hf.transverse,hf.eigen]
  rfl

lemma scalar_eigen (h : LineChart B a b A H W V) (hb : U ⊆ B)
    (hn : ∀ x ∈ U, H (pair a b x) 2 ≠ 0)
    (hf : ∀ x ∈ U, Equations (normalized H V) (evolution A W (normalized H V)) t F (pair a b x)) :
    EigenOn U (F ∘ pair a b) t := by
  refine ⟨?_,fun _ hx => scalar_lap h (hb hx) (hn _ hx) (hf _ hx)⟩
  intro y hy
  have hc : ContDiffAt ℝ 2 F (pair a b y) := (hf y hy).smooth 2
  exact (hc.comp y (labels h (hb hy)).contDiffAt).contDiffWithinAt

lemma scalar_analytic (h : LineChart B a b A H W V) (ho : IsOpen U) (hb : U ⊆ B)
    (hf : EigenOn U (F ∘ pair a b) t) : AnalyticOnNhd ℝ F (pair a b '' U) :=
  analytic_profile ho (fun _ hx => h.first _ (hb hx)) (fun _ hx => h.second _ (hb hx))
    (fun _ hx => h.reg _ (hb hx)) (Reg.eigen_analytic ho hf) (fun _ _ => rfl)

end Flat
end Reduced
end Heat.Flows
