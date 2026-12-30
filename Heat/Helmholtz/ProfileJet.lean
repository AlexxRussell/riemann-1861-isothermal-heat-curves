module

public import Heat.Helmholtz.PencilUniqueness
public import Heat.Helmholtz.RankTwoAtlas

@[expose] public section

/-! For fixed normalized Gram coefficients and drift, the profile of a
Helmholtz mode is uniquely determined by four real numbers. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


open Bivariate

variable {C D : Labels → Point} {W : Labels → Labels} {p : Labels}
    {F G : Labels → ℝ} {μ : ℝ}

structure Pencil (C D : Labels → Point) (W : Labels → Labels) (p : Labels) : Prop where
  left : AnalyticAt ℝ C p
  right : AnalyticAt ℝ D p
  flow : AnalyticAt ℝ W p
  res : resultant (C p) (D p) ≠ 0
  norm : ∀ᶠ q in 𝓝 p, C q 2 = 0 ∧ D q 2 = 1

def profileData (C : Labels → Point) (F : Labels → ℝ) (p : Labels) : Fin 4 → ℝ :=
  ![F p,fderiv ℝ F p e₁,fderiv ℝ F p e₂,
    2*C p 1*Hess F p e₁ e₁ - C p 0*Hess F p e₁ e₂]

lemma Ordinary.pencil {a b : Scalar} {x : Point} (h : Ordinary a b x C D W) :
    Pencil C D W (pair a b x) := ⟨h.intercept,h.direction,h.analytic,h.positive.ne',h.normalized⟩

namespace Pencil

lemma analytic_component {n : ℕ} {A : Labels → Fin n → ℝ} (h : AnalyticAt ℝ A p)
    (i : Fin n) : AnalyticAt ℝ (fun q => A q i) p :=
  (contDiffAt_pi.mp (h.contDiffAt (n:=ω)) i).analyticAt

def system (h : Pencil C D W p) (μ : ℝ) : Order.System p :=
  ⟨Bivariate.atPoint (analytic_component h.left 0),Bivariate.atPoint (analytic_component h.left 1),
   Bivariate.atPoint (analytic_component h.right 0),Bivariate.atPoint (analytic_component h.right 1),
   Bivariate.atPoint (analytic_component h.flow 0),Bivariate.atPoint (analytic_component h.flow 1),scalar p μ⟩

lemma unit (h : Pencil C D W p) (μ : ℝ) :
    Order.evaluate p (h.system μ).res ≠ 0 := by
  simpa only [resultant,Order.System.res,system,map_add,map_sub,map_pow,map_mul,map_ofNat,
    Order.evaluate_at] using h.res

lemma germ (h : Pencil C D W p) (hf : AnalyticAt ℝ F p)
    (he : ∀ᶠ q in 𝓝 p, FlowEquation C D W F μ q) :
    Order.Solution (h.system μ) (Bivariate.atPoint hf) := by
  constructor
  · apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hf.eventually_analyticAt,he,h.norm] with q hq hq' hq''
    change C q 0 * step e₁ (step e₁ F) q + 2*C q 1 * step e₁ (step e₂ F) q +
      W q 0 * step e₁ F q + W q 1 * step e₂ F q = μ*F q
    have hh := hq'.2
    have hw : fderiv ℝ F q (W q) = W q 0 * step e₁ F q + W q 1 * step e₂ F q := by
      conv => lhs; rw [labels_decomp (W q),map_add,map_smul,map_smul]
      rfl
    simp only [normal_steps hq,dot₃,Matrix.cons_val,hq''.1,hw] at hh
    linear_combination hh
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt,he,h.norm] with q hq hq' hq''
  change D q 0 * step e₁ (step e₁ F) q + 2*D q 1 * step e₁ (step e₂ F) q +
    step e₂ (step e₂ F) q = 0
  have hh := hq'.1
  simp only [normal_steps hq,dot₃,Matrix.cons_val,hq''.2] at hh
  linear_combination hh

lemma datum_eq (h : Pencil C D W p) (μ : ℝ) (hf : AnalyticAt ℝ F p) :
    Order.datum (h.system μ) (Bivariate.atPoint hf) = profileData C F p := by
  change (![F p,step e₁ F p,step e₂ F p,2*C p 1*step e₁ (step e₁ F) p -
    C p 0*step e₁ (step e₂ F) p] : Fin 4 → ℝ) = _
  rw [step_second _ _ hf,step_second _ _ hf]
  rfl

theorem unique (h : Pencil C D W p) (hf : AnalyticAt ℝ F p) (hg : AnalyticAt ℝ G p)
    (he : ∀ᶠ q in 𝓝 p, FlowEquation C D W F μ q)
    (he' : ∀ᶠ q in 𝓝 p, FlowEquation C D W G μ q)
    (hd : profileData C F p = profileData C G p) : F =ᶠ[𝓝 p] G := by
  apply (Bivariate.eq_iff hf hg).mp
  apply (h.germ hf he).unique (h.germ hg he') (h.unit _)
  rw [h.datum_eq,h.datum_eq,hd]

end Pencil

end Heat.Helmholtz.Fiber
