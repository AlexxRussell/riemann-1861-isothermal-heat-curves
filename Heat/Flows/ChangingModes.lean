module

public import Heat.Flows.BivariateODE
public import Heat.Flows.ChangingSymbol

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Changing
open Bivariate
open scoped ContDiff


variable {p : Labels} {F : Labels → ℝ}

def form (r s a b : ℝ) (z : Labels) := r+s*z 0+z 1*(a*cos (z 0)+b*sin (z 0))

def modes (p : Labels) (r s a b : ℝ) : germs p :=
  scalar p r + scalar p s * label p 0 + label p 1 * (scalar p a * C p + scalar p b * S p)

lemma form_analytic (r s a b : ℝ) (p : Labels) : AnalyticAt ℝ (form r s a b) p :=
  ContDiffAt.analyticAt (by unfold form;fun_prop)

lemma form_at (r s a b : ℝ) (p : Labels) :
    atPoint (form_analytic r s a b p) = modes p r s a b := rfl

lemma project_modes (r s a b : ℝ) (p : Labels) :
    evolution (modes p r s a b) = label p 1 * (scalar p a*C p + scalar p b*S p) := by
  simp [evolution,euler,modes]

lemma oscillator (a b : ℝ) (p : Labels) :
    X (X (scalar p a*C p + scalar p b*S p)) = -(scalar p a*C p + scalar p b*S p) := by
  simp
  ring

lemma all_modes (r s a b : ℝ) (p : Labels) : constraint (modes p r s a b) = 0 := by
  rw [constraint,project_modes]
  simp [modes]
  ring

theorem recover (hF : AnalyticAt ℝ F p) (h : constraint (atPoint hF) = 0)
    (ht : constraint (evolution (atPoint hF)) = 0) :
    ∃ r s a b : ℝ, F =ᶠ[𝓝 p] form r s a b := by
  obtain ⟨A,B,hAB,h₁,h₂,h₃,h₄⟩ := split _ h ht
  obtain ⟨r,s,hr⟩ := straight _ h₂ h₁
  obtain ⟨a,b,ha⟩ := sinusoidal _ h₄ h₃
  refine ⟨r,s,a,b,(eq_iff hF (form_analytic r s a b p)).mp ?_⟩
  rw [hAB,hr,ha]
  rfl


lemma scalar_zero {c : ℝ} (h : scalar p c = 0) : c = 0 :=
  ((zero_iff _).mp h).self_of_nhds

lemma modes_zero {r s a b : ℝ} (h : modes p r s a b = 0) : r = 0 ∧ s = 0 ∧ a = 0 ∧ b = 0 := by
  have he := congrArg Y h
  simp [modes] at he
  have hd := congrArg X he
  simp at hd
  have ha : a = 0 := by
    apply scalar_zero (p := p)
    linear_combination C p * he - S p * hd - scalar p a * circle p
  have hb : b = 0 := by
    apply scalar_zero (p := p)
    linear_combination S p * he + C p * hd - scalar p b * circle p
  have hs := congrArg X h
  have hz : scalar p 0 = 0 := rfl
  simp [modes,ha,hb,hz] at hs
  have hs' := scalar_zero hs
  simp [modes,ha,hb,hs',hz] at h
  exact ⟨scalar_zero h,hs',ha,hb⟩

theorem form_unique {r s a b R L A D : ℝ} (he : form r s a b =ᶠ[𝓝 p] form R L A D) :
    r = R ∧ s = L ∧ a = A ∧ b = D := by
  have hh : form (r-R) (s-L) (a-A) (b-D) =ᶠ[𝓝 p] 0 := by
    filter_upwards [he] with z hz
    simp only [form,Pi.zero_apply] at *
    linear_combination hz
  have h := modes_zero (p := p) (r := r-R) (s := s-L) (a := a-A) (b := b-D)
    ((zero_iff (form_analytic _ _ _ _ p)).mpr hh)
  simpa only [sub_eq_zero] using h

end Changing
end Heat.Flows
