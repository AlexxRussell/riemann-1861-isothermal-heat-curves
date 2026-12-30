module

public import Heat.Helmholtz.ConePair

@[expose] public section

/-! Fundamental systems at any real spectral value.  The Wronskian gives
both uniqueness and continuation from one nonempty interval. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Cone

open Weighted

variable {B : Set Point} {x : Point} {f g : ℝ → ℝ} {σ : ℝ}


def Initial (σ z c : ℝ) (f : ℝ → ℝ) : Prop :=
  Oscillator σ f ∧ f z = 1 ∧ deriv f z = c

lemma positive {k : ℝ} (hk : k ≠ 0) (z c : ℝ) :
    Initial (2*k^2) z c
      (fun t => ((1+c/k)/2)*exp (k*(t-z)) + ((1-c/k)/2)*exp (-k*(t-z))) := by
  let f := fun t => k*(t-z)
  let g := fun t => -k*(t-z)
  let a := (1+c/k)/2
  let b := (1-c/k)/2
  have hd (t : ℝ) : HasDerivAt f k t :=
    (((hasDerivAt_id' t).sub_const z).const_mul k).congr_deriv (by ring)
  have he (t : ℝ) : HasDerivAt g (-k) t :=
    (((hasDerivAt_id' t).sub_const z).const_mul (-k)).congr_deriv (by ring)
  have hh : deriv (fun t => a * exp (f t) + b * exp (g t)) =
      fun t => (a*k)*exp (f t) + (b*(-k))*exp (g t) := by
    funext t
    exact ((((hd t).exp.const_mul a).fun_add ((he t).exp.const_mul b)).congr_deriv (by ring)).deriv
  change Initial _ _ _ (fun t => a * exp (f t) + b * exp (g t))
  refine ⟨⟨by unfold f g; fun_prop,?_⟩,by simp [f,g,a,b]; ring,?_⟩
  · intro t
    rw [hh,(((hd t).exp.const_mul (a*k)).fun_add ((he t).exp.const_mul (b*(-k)))).deriv]
    ring
  rw [hh]
  simp [f,g,a,b]
  field_simp
  ring

lemma negative {k : ℝ} (hk : k ≠ 0) (z c : ℝ) :
    Initial (-(2*k^2)) z c (fun t => cos (k*(t-z)) + (c/k)*sin (k*(t-z))) := by
  let f := fun t => k*(t-z)
  have hd (t : ℝ) : HasDerivAt f k t :=
    (((hasDerivAt_id' t).sub_const z).const_mul k).congr_deriv (by ring)
  have hh : deriv (fun t => cos (k*(t-z)) + (c/k)*sin (k*(t-z))) =
      fun t => (-k)*sin (f t) + c*cos (f t) := by
    funext t
    exact (((hd t).cos.fun_add ((hd t).sin.const_mul (c/k))).congr_deriv
      (by field_simp)).deriv
  refine ⟨⟨by fun_prop,?_⟩,by simp,by rw [hh]; simp [f]⟩
  intro t
  rw [hh,(((hd t).sin.const_mul (-k)).fun_add ((hd t).cos.const_mul c)).deriv]
  unfold f
  field_simp
  ring

lemma zero (z c : ℝ) : Initial 0 z c (fun t => 1+c*(t-z)) := by
  have hh : deriv (fun t => 1+c*(t-z)) = fun _ => c := by
    funext t
    exact (((((hasDerivAt_id' t).sub_const z).const_mul c).const_add 1).congr_deriv
      (by ring)).deriv
  exact ⟨⟨by fun_prop,by simp [hh]⟩,by simp,by rw [hh]⟩

theorem initial (σ z c : ℝ) : ∃ f, Initial σ z c f := by
  rcases lt_trichotomy σ 0 with hs|rfl|hs
  · have hk := Real.sqrt_pos.mpr (show 0 < -σ/2 by linarith)
    have he := Real.sq_sqrt (show 0 ≤ -σ/2 by linarith)
    rw [show σ = -(2*(√(-σ/2))^2) by linarith]
    exact ⟨_,negative hk.ne' z c⟩
  · exact ⟨_,zero z c⟩
  have hk := Real.sqrt_pos.mpr (show 0 < σ/2 by linarith)
  have he := Real.sq_sqrt (show 0 ≤ σ/2 by linarith)
  rw [show σ = 2*(√(σ/2))^2 by linarith]
  exact ⟨_,positive hk.ne' z c⟩

variable {I : Set ℝ} {t z : ℝ}

def OnInterval (I : Set ℝ) (σ : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ z ∈ I, ContDiffAt ℝ 2 f z) ∧ ∀ z ∈ I, 2*deriv (deriv f) z = σ*f z

lemma Oscillator.restrict (hf : Oscillator σ f) (I : Set ℝ) : OnInterval I σ f :=
  ⟨fun _ _ => hf.1.contDiffAt,fun z _ => hf.2 z⟩

def W (f g : ℝ → ℝ) (t : ℝ) := f t * deriv g t - deriv f t * g t

lemma derivatives (ho : IsOpen I) (hf : OnInterval I σ f) (ht : t ∈ I) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (σ*f t/2) t := by
  have h : ContDiffOn ℝ 2 f I := fun s hs => (hf.1 s hs).contDiffWithinAt
  have hd := (h.deriv_of_isOpen (m:=1) ho (by decide)).contDiffAt (ho.mem_nhds ht)
  refine ⟨((hf.1 t ht).differentiableAt (by decide)).hasDerivAt,?_⟩
  exact (hd.differentiableAt (by decide)).hasDerivAt.congr_deriv (by linarith [hf.2 t ht])

lemma wronskian (ho : IsOpen I) (hc : IsPreconnected I) (hf : OnInterval I σ f)
    (hg : OnInterval I σ g) (ht : t ∈ I) (hz : z ∈ I) : W f g t = W f g z := by
  have hd (s) (hs : s ∈ I) : HasDerivAt (W f g) 0 s := by
    obtain ⟨a,b⟩ := derivatives ho hf hs
    obtain ⟨u,v⟩ := derivatives ho hg hs
    exact ((a.mul v).sub (b.mul u)).congr_deriv (by ring)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun _ hs => (hd _ hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (hd _ hs).deriv) ht hz

lemma basis {u : ℝ → ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    (hf : Initial σ z 2 f) (hg : Initial σ z 3 g) (hu : OnInterval I σ u)
    (ht : t ∈ I) (hz : z ∈ I) :
    u t = (3*u z - deriv u z)*f t + (deriv u z - 2*u z)*g t := by
  have e := wronskian ho hc (hf.1.restrict I) (hg.1.restrict I) ht hz
  have p := wronskian ho hc (hf.1.restrict I) hu ht hz
  have q := wronskian ho hc hu (hg.1.restrict I) ht hz
  simp only [W,hf.2.1,hg.2.1,hf.2.2,hg.2.2] at e p q
  linear_combination f t * q + g t * p - u t * e

end Cone

end Heat.Helmholtz.Fiber
