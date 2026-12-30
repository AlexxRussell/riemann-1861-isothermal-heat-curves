module

public import Heat.Helmholtz.LineDet

@[expose] public section

/-! Agreement of all spatial derivatives on a line gives the corresponding contact derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p t : Point} {r : ℝ} {f g : Scalar} {n : ℕ}

def Jet : ℕ → Scalar → Scalar → Point → Prop
  | 0, f, g, x => f x = g x
  | n+1, f, g, x => f x = g x ∧ ∀ u, Jet n (D u f) (D u g) x

lemma jet_iff (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    Jet n f g p ↔ atPoint hf - atPoint hg ∈ vanish p n := by
  induction n generalizing f g with
  | zero => rw [Jet,zero_jet,map_sub,evaluate_at,evaluate_at,sub_eq_zero]
  | succ n ih =>
    rw [Jet]
    constructor
    · rintro ⟨he,hh⟩
      apply next (by rw [map_sub,evaluate_at,evaluate_at,he,sub_self])
      intro w
      rw [diff_sub]
      exact (ih (anaD hf w) (anaD hg w)).mp (hh w)
    intro h
    refine ⟨?_,fun w => (ih (anaD hf w) (anaD hg w)).mpr ?_⟩
    · simpa only [map_sub,evaluate_at,sub_eq_zero] using eval_zero h
    rw [← value,← value,← diff_sub]
    exact lower h w

lemma Jet.base (h : Jet n f g p) : f p = g p := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

lemma slope (hf : AnalyticAt ℝ f (ray p t r)) (hg : AnalyticAt ℝ g (ray p t r))
    (h : ∀ᶠ s in 𝓝 r, f (ray p t s) = g (ray p t s)) :
    D t f (ray p t r) = D t g (ray p t r) := by
  have h₁ := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt r (ray_derivative p t r)
  have h₂ := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt r (ray_derivative p t r)
  exact h₁.unique (h₂.congr_of_eventuallyEq h)

theorem contact (hf : AnalyticAt ℝ f (ray p t r)) (hg : AnalyticAt ℝ g (ray p t r))
    (h : ∀ᶠ s in 𝓝 r, Jet n f g (ray p t s)) :
    diff t (atPoint hf - atPoint hg) ∈ vanish (ray p t r) n := by
  have he := slope hf hg (h.mono fun _ hs => hs.base)
  have hz : evaluate (ray p t r) (diff t (atPoint hf - atPoint hg)) = 0 := by
    rw [diff_sub,map_sub,value,value,evaluate_at,evaluate_at,he,sub_self]
  clear he
  induction n generalizing f g with
  | zero => exact zero_jet.mpr hz
  | succ n ih =>
    apply next hz
    intro w
    rw [comm w t,diff_sub w]
    have hh : ∀ᶠ s in 𝓝 r, Jet n (D w f) (D w g) (ray p t s) :=
      h.mono fun _ hs => hs.2 w
    apply ih (anaD hf w) (anaD hg w) hh
    have hs := slope (anaD hf w) (anaD hg w) (hh.mono fun _ hs => hs.base)
    rw [diff_sub,map_sub,value,value,evaluate_at,evaluate_at,hs,sub_self]

end Heat.Helmholtz.Line
