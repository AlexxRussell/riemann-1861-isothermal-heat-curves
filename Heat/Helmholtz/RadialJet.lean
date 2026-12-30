module

public import Heat.Helmholtz.Polarization

@[expose] public section

/-! Second derivatives along a real curve in the complex image plane. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


def Jet (f : ℝ → ℂ) (u v : ℂ) : Prop :=
  ∃ d : ℝ → ℂ, (∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) ∧ d 0 = u ∧ HasDerivAt d v 0

variable {f g : ℝ → ℂ} {u v w z : ℂ}

lemma Jet.first (h : Jet f u v) : HasDerivAt f u 0 := by
  obtain ⟨d,hd,rfl,_⟩ := h
  exact hd.self_of_nhds

lemma Jet.second (h : Jet f u v) : HasDerivAt (deriv f) v 0 := by
  obtain ⟨d,hd,_,h'⟩ := h
  exact h'.congr_of_eventuallyEq (hd.mono fun _ hh => hh.deriv)

lemma Jet.unique (hf : Jet f u v) (hg : Jet g w z) (he : f =ᶠ[𝓝 0] g) : u = w ∧ v = z :=
  ⟨hf.first.deriv.symm.trans (he.deriv_eq.trans hg.first.deriv),
    hf.second.deriv.symm.trans (he.deriv.deriv_eq.trans hg.second.deriv)⟩

lemma Jet.rename (h : Jet f u v) (e : u = w) (e' : v = z) : Jet f w z :=
  e ▸ e' ▸ h

lemma Jet.add (hf : Jet f u v) (hg : Jet g w z) :
    Jet (fun t => f t + g t) (u+w) (v+z) := by
  obtain ⟨d,hd,rfl,h'⟩ := hf
  obtain ⟨e,he,rfl,k'⟩ := hg
  refine ⟨_,?_,rfl,h'.add k'⟩
  exact (hd.and he).mono fun _ h => h.1.add h.2

lemma Jet.mul_const (hf : Jet f u v) (c : ℂ) :
    Jet (fun t => f t * c) (u*c) (v*c) := by
  obtain ⟨d,hd,rfl,h'⟩ := hf
  refine ⟨_,?_,rfl,h'.mul_const c⟩
  exact hd.mono fun _ h => h.mul_const c

lemma Jet.mul (hf : Jet f u v) (hg : Jet g w z) :
    Jet (fun t => f t * g t) (u*g 0 + f 0*w) (v*g 0 + 2*u*w + f 0*z) := by
  obtain ⟨d,hd,rfl,h'⟩ := hf
  obtain ⟨e,he,rfl,k'⟩ := hg
  have h := (h'.fun_mul he.self_of_nhds).add (hd.self_of_nhds.fun_mul k')
  refine ⟨fun t => d t * g t + f t * e t,?_,rfl,?_⟩
  · exact (hd.and he).mono fun _ h => h.1.fun_mul h.2
  convert h using 1
  ring

lemma der_conj {t : ℝ} (hf : HasDerivAt f u t) :
    HasDerivAt (fun s => conj (f s)) (conj u) t :=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hf

lemma Jet.star (hf : Jet f u v) :
    Jet (fun t => conj (f t)) (conj u) (conj v) := by
  obtain ⟨d,hd,rfl,h'⟩ := hf
  exact ⟨_,hd.mono fun _ h => der_conj h,rfl,der_conj h'⟩

lemma Jet.post {k : ℂ → ℂ} (hf : Jet f u v) (hk : AnalyticAt ℂ k (f 0)) :
    Jet (fun t => k (f t)) (deriv k (f 0)*u)
      (deriv (deriv k) (f 0)*u^2 + deriv k (f 0)*v) := by
  obtain ⟨d,hd,rfl,h'⟩ := hf
  have hf' := hd.self_of_nhds
  have h := (hk.deriv.differentiableAt.hasDerivAt.comp 0 hf').fun_mul h'
  refine ⟨fun t => deriv k (f t) * d t,?_,rfl,?_⟩
  · filter_upwards [hd,hf'.continuousAt.eventually hk.eventually_analyticAt] with t ht ht'
    exact ht'.differentiableAt.hasDerivAt.comp _ ht
  simpa only [Function.comp_apply,sq,mul_assoc] using h

def wave (r t : ℝ) : ℂ := Real.exp (r*t)

@[simp] lemma wave_zero (r : ℝ) : wave r 0 = 1 := by simp [wave]

lemma wave_jet (r : ℝ) : Jet (wave r) r ((r:ℂ)^2) := by
  have h (t : ℝ) : HasDerivAt (wave r) (wave r t * r) t := by
    unfold wave
    simpa only [mul_one,ofReal_mul] using! (((hasDerivAt_id' t).const_mul r).exp.ofReal_comp)
  refine ⟨fun t => wave r t * r,Eventually.of_forall h,by simp,?_⟩
  simpa [sq] using (h 0).mul_const (r:ℂ)

end Heat.Helmholtz.Hol
