module

public import Heat.Helmholtz.JetPatch

@[expose] public section

/-! Analytic local graph of a simple complex root, using the real inverse function theorem. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {F : Point × ℂ → ℂ} {x : Point} {z d : ℂ}

def liftRoot (F : Point × ℂ → ℂ) (p : Point × ℂ) := (p.1,F p)

lemma invertible_root (hf : AnalyticAt ℝ F (x,z))
    (hd : HasDerivAt (fun w => F (x,w)) d z) (hn : d ≠ 0) :
    ∃ L : (Point × ℂ) ≃L[ℝ] (Point × ℂ),
      HasFDerivAt (liftRoot F) (L : (Point × ℂ) →L[ℝ] (Point × ℂ)) (x,z) := by
  let D := (ContinuousLinearMap.fst ℝ Point ℂ).prod (fderiv ℝ F (x,z))
  have ht : HasFDerivAt (liftRoot F) D (x,z) :=
    hasFDerivAt_fst.prodMk hf.differentiableAt.hasFDerivAt
  have ha : HasFDerivAt (fun w => F (x,w))
      ((fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inr ℝ Point ℂ)) z :=
    hf.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  have hh := ha.unique (hd.hasFDerivAt.restrictScalars ℝ)
  have hk : LinearMap.ker D.toLinearMap = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨u,v⟩ hv
    change (u,fderiv ℝ F (x,z) (u,v)) = (0,0) at hv
    have hu := (Prod.mk.inj hv).1
    subst u
    have he : v*d = 0 := by
      change ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) v = 0
      rw [← hh]
      exact (Prod.mk.inj hv).2
    exact Prod.ext rfl ((mul_eq_zero.mp he).resolve_right hn)
  have hs : LinearMap.range D.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective D hk hs,ht⟩

lemma root_graph (hf : AnalyticAt ℝ F (x,z))
    (hd : HasDerivAt (fun w => F (x,w)) d z) (hn : d ≠ 0) (hz : F (x,z) = 0) :
    ∃ g : Point → ℂ, AnalyticAt ℝ g x ∧ ∀ᶠ t in 𝓝 (x,z), F t = 0 → t.2 = g t.1 := by
  obtain ⟨L,hL⟩ := invertible_root hf hd hn
  have ht : ContDiffAt ℝ ω (liftRoot F) (x,z) := contDiffAt_fst.prodMk hf.contDiffAt
  let g := ht.localInverse hL (by decide)
  let e := fun y : Point => (y,(0:ℂ))
  have h₀ : ContDiffAt ℝ ω g (e x) := by
    have he : e x = liftRoot F (x,z) := Prod.ext rfl hz.symm
    rw [he]
    exact ht.to_localInverse hL (by decide)
  have hm : ContDiffAt ℝ ω (fun y => (g (e y)).2) x :=
    (h₀.comp x (contDiffAt_id.prodMk contDiffAt_const)).snd
  refine ⟨_,hm.analyticAt,?_⟩
  have hh : ∀ᶠ t in 𝓝 (x,z), g (liftRoot F t) = t :=
    (ht.hasStrictFDerivAt hL (by decide)).eventually_left_inverse
  filter_upwards [hh] with t ht he
  have hh : liftRoot F t = e t.1 := Prod.ext rfl he
  rw [hh] at ht
  exact congrArg Prod.snd ht.symm

end Heat.Helmholtz.ScalarJet
