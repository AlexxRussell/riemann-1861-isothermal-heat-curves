module

public import Heat.Helmholtz.Divergence
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! Analytic spatial germs form a domain with three commuting derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix

def germs (p : Point) : Subring (Germ (𝓝 p) ℝ) where
  carrier := {a | ∃ F : Point → ℝ, AnalyticAt ℝ F p ∧ (F : Germ (𝓝 p) ℝ) = a}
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

variable {p : Point} {F G : Point → ℝ}

def atPoint (h : AnalyticAt ℝ F p) : germs p := ⟨F,F,h,rfl⟩

lemma eq_iff (hF : AnalyticAt ℝ F p) (hG : AnalyticAt ℝ G p) :
    atPoint hF = atPoint hG ↔ F =ᶠ[𝓝 p] G := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

lemma zero_iff (hF : AnalyticAt ℝ F p) :
    atPoint hF = 0 ↔ ∀ᶠ z in 𝓝 p, F z = 0 :=
  eq_iff hF (show AnalyticAt ℝ (fun _ : Point => (0:ℝ)) p from analyticAt_const)

lemma rep (f : germs p) : ∃ F, ∃ hF : AnalyticAt ℝ F p, atPoint hF = f := by
  obtain ⟨F,hF,he⟩ := f.property
  exact ⟨F,hF,Subtype.ext he⟩

def raw (v : Point) : Germ (𝓝 p) ℝ → Germ (𝓝 p) ℝ :=
  Germ.map' (D v) (by
    intro F G he
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    exact congrArg (fun L : Point →L[ℝ] ℝ => L v) (EventuallyEq.fderiv_eq hz))

def diff (v : Point) (f : germs p) : germs p :=
  ⟨raw v f.val,by
    obtain ⟨F,hF,rfl⟩ := rep f
    exact ⟨_,anaD hF v,rfl⟩⟩

lemma value (v : Point) (h : AnalyticAt ℝ F p) :
    diff v (atPoint h) = atPoint (anaD h v) := rfl

lemma comm (v w : Point) (f : germs p) :
    diff v (diff w f) = diff w (diff v f) := by
  obtain ⟨F,hF,rfl⟩ := rep f
  rw [value,value,value,value,eq_iff]
  filter_upwards [hF.eventually_analyticAt] with z hz
  exact D_comm v w hz

@[simp] lemma diff_add (v : Point) (f g : germs p) :
    diff v (f+g) = diff v f + diff v g := by
  obtain ⟨F,hF,rfl⟩ := rep f
  obtain ⟨G,hG,rfl⟩ := rep g
  apply (eq_iff (anaD (hF.add hG) v)
    ((anaD hF v).add (anaD hG v))).mpr
  filter_upwards [hF.eventually_analyticAt,hG.eventually_analyticAt] with z hf hg
  change fderiv ℝ (F + G) z v = _
  rw [fderiv_add hf.differentiableAt hg.differentiableAt]
  rfl

@[simp] lemma diff_neg (v : Point) (f : germs p) :
    diff v (-f) = -diff v f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  apply (eq_iff (anaD hF.neg v) (anaD hF v).neg).mpr
  filter_upwards with z
  change fderiv ℝ (-F) z v = _
  rw [fderiv_neg]
  rfl

@[simp] lemma diff_sub (v : Point) (f g : germs p) :
    diff v (f-g) = diff v f - diff v g := by simp [sub_eq_add_neg]

@[simp] lemma diff_mul (v : Point) (f g : germs p) :
    diff v (f*g) = diff v f * g + f * diff v g := by
  obtain ⟨F,hF,rfl⟩ := rep f
  obtain ⟨G,hG,rfl⟩ := rep g
  apply (eq_iff (anaD (hF.mul hG) v)
    (((anaD hF v).mul hG).add (hF.mul (anaD hG v)))).mpr
  filter_upwards [hF.eventually_analyticAt,hG.eventually_analyticAt] with z hf hg
  change fderiv ℝ (F * G) z v = _
  rw [fderiv_mul hf.differentiableAt hg.differentiableAt]
  simp [D,smul_eq_mul,mul_comm,add_comm]


def const (p : Point) : ℝ →+* germs p where
  toFun c := atPoint (show AnalyticAt ℝ (fun _ : Point => c) p from analyticAt_const)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma diff_const (v : Point) (c : ℝ) : diff v (const p c) = 0 := by
  apply (zero_iff (anaD (show AnalyticAt ℝ (fun _ : Point => c) p from analyticAt_const) v)).mpr
  filter_upwards with z
  exact D_const v z c

instance instNontrivial (p : Point) : Nontrivial (germs p) := by
  refine ⟨0,1,fun h => (zero_ne_one : (0:ℝ) ≠ 1) ?_⟩
  exact (show (0:ℝ) = 1 from ((eq_iff (F := fun _ => (0:ℝ)) (G := fun _ => (1:ℝ)) (p := p) analyticAt_const analyticAt_const).mp h).eq_of_nhds)

instance instNoZeroDivisors (p : Point) : NoZeroDivisors (germs p) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro f g h
    obtain ⟨F,hF,rfl⟩ := rep f
    obtain ⟨G,hG,rfl⟩ := rep g
    have hv := (zero_iff (hF.mul hG)).mp h
    obtain ⟨U,ho,hc,hp,hu⟩ := neighborhood_ball
      (hF.eventually_analyticAt.and (hG.eventually_analyticAt.and hv))
    rw [zero_iff,zero_iff]
    by_cases hs : ∀ y ∈ U, F y = 0
    · exact Or.inl ((ho.eventually_mem hp).mono hs)
    push Not at hs
    obtain ⟨z,hz,hne⟩ := hs
    have hg : AnalyticOnNhd ℝ G U := fun y hy => (hu _ hy).2.1
    have he : G =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ho.eventually_mem hz,(hu z hz).1.continuousAt.eventually_ne hne] with y hy hy'
      exact (mul_eq_zero.mp (show F y * G y = 0 from (hu y hy).2.2)).resolve_left hy'
    have eq := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz he
    exact Or.inr ((ho.eventually_mem hp).mono fun _ hy => eq hy)

instance instIsDomain (p : Point) : IsDomain (germs p) :=
  NoZeroDivisors.to_isDomain (germs p)

end Heat.Helmholtz.Null
