module

public import Heat.Flows.Isotropic
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Bivariate
open scoped ContDiff


/-- Analytic functions of two labels, identified when they agree on
a neighbourhood. Differential identities can be manipulated directly
in this commutative ring, without choosing a common rectangle first. -/
def germs (p : Labels) : Subring (Germ (𝓝 p) ℝ) where
  carrier := {a | ∃ F : Labels → ℝ, AnalyticAt ℝ F p ∧ (F : Germ (𝓝 p) ℝ) = a}
  zero_mem' := ⟨fun _ => 0,analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩
    exact ⟨_,hF.add hG,rfl⟩
  neg_mem' := by
    rintro _ ⟨F,hF,rfl⟩
    exact ⟨_,hF.neg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩
    exact ⟨_,hF.mul hG,rfl⟩

variable {p : Labels} {F G : Labels → ℝ}

def atPoint (h : AnalyticAt ℝ F p) : germs p := ⟨F,F,h,rfl⟩

lemma eq_iff (hF : AnalyticAt ℝ F p) (hG : AnalyticAt ℝ G p) :
    atPoint hF = atPoint hG ↔ F =ᶠ[𝓝 p] G := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

lemma zero_iff (hF : AnalyticAt ℝ F p) :
    atPoint hF = 0 ↔ ∀ᶠ z in 𝓝 p, F z = 0 :=
  eq_iff hF (show AnalyticAt ℝ (fun _ : Labels => (0:ℝ)) p from analyticAt_const)

lemma rep (f : germs p) : ∃ F, ∃ hF : AnalyticAt ℝ F p, atPoint hF = f := by
  obtain ⟨F,hF,he⟩ := f.property
  exact ⟨F,hF,Subtype.ext he⟩

def step (v : Labels) (F : Labels → ℝ) (p : Labels) := fderiv ℝ F p v

lemma step_analytic (h : AnalyticAt ℝ F p) (v : Labels) : AnalyticAt ℝ (step v F) p :=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt

def raw (v : Labels) : Germ (𝓝 p) ℝ → Germ (𝓝 p) ℝ :=
  Germ.map' (step v) (by
    intro F G he
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    exact congrArg (fun L : Labels →L[ℝ] ℝ => L v) (EventuallyEq.fderiv_eq hz))

def diff (v : Labels) (f : germs p) : germs p :=
  ⟨raw v f.val,by
    obtain ⟨F,hF,rfl⟩ := rep f
    exact ⟨_,step_analytic hF v,rfl⟩⟩

lemma value (v : Labels) (h : AnalyticAt ℝ F p) :
    diff v (atPoint h) = atPoint (step_analytic h v) := rfl

lemma step_second (v w : Labels) (h : AnalyticAt ℝ F p) :
    step v (step w F) p = Hess F p v w := by
  unfold step Hess
  rw [fderiv_clm_apply h.fderiv.differentiableAt (differentiableAt_const w)]
  simp


lemma comm (v w : Labels) (f : germs p) :
    diff v (diff w f) = diff w (diff v f) := by
  obtain ⟨F,hF,rfl⟩ := rep f
  rw [value,value,value,value,eq_iff]
  filter_upwards [hF.eventually_analyticAt] with z hz
  rw [step_second _ _ hz,step_second _ _ hz]
  exact (hz.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq v w

@[simp] lemma diff_add (v : Labels) (f g : germs p) :
    diff v (f+g) = diff v f + diff v g := by
  obtain ⟨F,hF,rfl⟩ := rep f
  obtain ⟨G,hG,rfl⟩ := rep g
  apply (eq_iff (step_analytic (hF.add hG) v)
    ((step_analytic hF v).add (step_analytic hG v))).mpr
  filter_upwards [hF.eventually_analyticAt,hG.eventually_analyticAt] with z hf hg
  change fderiv ℝ (F + G) z v = _
  rw [fderiv_add hf.differentiableAt hg.differentiableAt]
  rfl

@[simp] lemma diff_neg (v : Labels) (f : germs p) :
    diff v (-f) = -diff v f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  apply (eq_iff (step_analytic hF.neg v) (step_analytic hF v).neg).mpr
  filter_upwards with z
  change fderiv ℝ (-F) z v = _
  rw [fderiv_neg]
  rfl

@[simp] lemma diff_sub (v : Labels) (f g : germs p) :
    diff v (f-g) = diff v f - diff v g := by simp [sub_eq_add_neg]

@[simp] lemma diff_mul (v : Labels) (f g : germs p) :
    diff v (f*g) = diff v f * g + f * diff v g := by
  obtain ⟨F,hF,rfl⟩ := rep f
  obtain ⟨G,hG,rfl⟩ := rep g
  apply (eq_iff (step_analytic (hF.mul hG) v)
    (((step_analytic hF v).mul hG).add (hF.mul (step_analytic hG v)))).mpr
  filter_upwards [hF.eventually_analyticAt,hG.eventually_analyticAt] with z hf hg
  change fderiv ℝ (F * G) z v = _
  rw [fderiv_mul hf.differentiableAt hg.differentiableAt]
  simp [step,smul_eq_mul,mul_comm,add_comm]

def scalar (p : Labels) (c : ℝ) : germs p :=
  atPoint (show AnalyticAt ℝ (fun _ : Labels => c) p from analyticAt_const)

@[simp] lemma diff_scalar (v : Labels) (c : ℝ) : diff v (scalar p c) = 0 := by
  rw [scalar,value,zero_iff]
  filter_upwards with z
  simp [step]

@[simp] lemma diff_zero (v : Labels) : diff v (0 : germs p) = 0 := diff_scalar v 0
@[simp] lemma diff_one (v : Labels) : diff v (1 : germs p) = 0 := diff_scalar v 1


lemma scalar_cancel {f : germs p} {r : ℝ} (hr : r ≠ 0) (h : scalar p r*f = 0) : f = 0 := by
  obtain ⟨F,hF,rfl⟩ := rep f
  have e : (fun z => r * F z) =ᶠ[𝓝 p] fun _ => (0:ℝ) := Germ.coe_eq.mp (congrArg Subtype.val h)
  exact (zero_iff hF).mpr (e.mono fun _ hz => (mul_eq_zero.mp hz).resolve_left hr)

lemma four_cancel {f : germs p} (h : 4*f = 0) : f = 0 := by
  have hw : f + f + f + f = 0 := by linear_combination h
  obtain ⟨F,hF,rfl⟩ := rep f
  have e : (fun z => F z + F z + F z + F z) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    Germ.coe_eq.mp (congrArg Subtype.val hw)
  exact (zero_iff hF).mpr (e.mono (fun z hz => by linarith))


def label (p : Labels) (i : Fin 2) : germs p :=
  atPoint (show AnalyticAt ℝ (fun z : Labels => z i) p from
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i (n := ω)).contDiffAt.analyticAt)

lemma diff_label (p : Labels) (v : Labels) (i : Fin 2) :
    diff v (label p i) = scalar p (v i) := by
  rw [label,value,scalar,eq_iff]
  filter_upwards with z
  unfold step
  rw [(hasFDerivAt_apply (𝕜 := ℝ) i z).fderiv]
  rfl

abbrev X (f : germs p) := diff e₁ f
abbrev Y (f : germs p) := diff e₂ f

@[simp] lemma X_left : X (label p 0) = 1 := diff_label p e₁ 0
@[simp] lemma X_right : X (label p 1) = 0 := diff_label p e₁ 1
@[simp] lemma Y_left : Y (label p 0) = 0 := diff_label p e₂ 0
@[simp] lemma Y_right : Y (label p 1) = 1 := diff_label p e₂ 1

lemma yx (f : germs p) : Y (X f) = X (Y f) := comm e₂ e₁ f

lemma two_cancel {f : germs p} (h : 2*f = 0) : f = 0 := by
  apply four_cancel
  linear_combination 2*h

@[simp] lemma diff_two (v : Labels) : diff v (2 : germs p) = 0 := by
  rw [show (2 : germs p) = 1+1 by ring,diff_add,diff_one,zero_add]

@[simp] lemma diff_four (v : Labels) : diff v (4 : germs p) = 0 := by
  rw [show (4 : germs p) = 2+2 by ring,diff_add,diff_two,zero_add]

end Bivariate
end Heat.Flows
