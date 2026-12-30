module

public import Heat.Helmholtz.ConeSpectral

@[expose] public section

/-! The two-dimensional spectral space on the cone is exact, including both
signs of the eigenvalue. At zero allow one additional constant. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Cone

open Weighted

variable {B : Set Point} {x : Point} {f g : ℝ → ℝ} {σ : ℝ}


variable {u : Scalar} {a b c z : ℝ}

lemma Oscillator.linear (hf : Oscillator σ f) (hg : Oscillator σ g) (a b : ℝ) :
    Oscillator σ (fun t => a*f t+b*g t) := by
  have hd (t) := derivatives isOpen_univ (hf.restrict univ) (mem_univ t)
  have he (t) := derivatives isOpen_univ (hg.restrict univ) (mem_univ t)
  have hh : deriv (fun t => a*f t+b*g t) =
      fun t => a*deriv f t+b*deriv g t := by
    funext t
    exact (((hd t).1.const_mul a).fun_add ((he t).1.const_mul b)).deriv
  refine ⟨(hf.1.const_smul a).add (hg.1.const_smul b),fun t => ?_⟩
  rw [hh,(((hd t).2.const_mul a).fun_add ((he t).2.const_mul b)).deriv]
  ring

lemma initial_derivative (hf : Initial σ z 2 f) (hg : Initial σ z 3 g) :
    deriv (fun t => a*f t+b*g t) z = 2*a + 3*b := by
  have d := (hf.1.1.differentiable (by decide) z).hasDerivAt
  have e := (hg.1.1.differentiable (by decide) z).hasDerivAt
  rw [((d.const_mul a).fun_add (e.const_mul b)).deriv,hf.2.2,hg.2.2]
  ring

lemma synthesis (ho : IsOpen B) (hB : B ⊆ upper)
    (hf : Oscillator σ f) (hc : σ*c = 0) (he : ∀ y ∈ B, u y = mode f y + c) :
    EigenOn B u σ ∧ ∀ y ∈ B, Helmholtz.Z H (mode exp) u y = 0 := by
  have h : SliceForm B u c f := ⟨fun z _ => hf.1.contDiffAt,he⟩
  have hu := h.basic ho hB
  have hh : EigenOn B u σ := by
    refine ⟨fun y hy => (hu.1 y hy).contDiffWithinAt,fun y hy => ?_⟩
    rw [h.lap ho hB hy,hf.2,he y hy,mode,mul_add,hc,add_zero,mul_left_comm]
  refine ⟨hh,fun y hy => ?_⟩
  apply Z_of_arc_constant ho hy (Reg.eigen_analytic ho (eig_H hB) _ hy)
    (Reg.eigen_analytic ho (exp_mode.eigen hB) _ hy) (Reg.eigen_analytic ho hh _ hy)
  rw [arc,same (hB hy)]
  exact fun z hz => hu.2.1 y hy _ hz _ (mem_arc _ _ hy)

theorem spectral_iff (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper) (hx : x ∈ B)
    (hf : Initial σ (s x) 2 f) (hg : Initial σ (s x) 3 g) :
    (EigenOn B u σ ∧ ∀ y ∈ B, Helmholtz.Z H (mode exp) u y = 0) ↔
    ∃ a b c : ℝ, σ*c = 0 ∧ ∀ y ∈ B, u y = a * mode f y + b * mode g y + c := by
  refine ⟨fun ⟨hu,hz⟩ => complete ho hc hB hx hf hg hu hz,?_⟩
  rintro ⟨a,b,c,hc,he⟩
  apply synthesis ho hB (hf.1.linear hg.1 a b) hc
  intro y hy
  rw [he y hy]
  unfold mode
  ring

theorem independent_basis (ho : IsOpen B) (hB : B ⊆ upper) (hx : x ∈ B)
    (hf : Initial σ (s x) 2 f) (hg : Initial σ (s x) 3 g)
    (he : ∀ y ∈ B, a * mode f y + b * mode g y + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := smooth (hB hx) hf.1.1.contDiffAt
  have h' := smooth (hB hx) hg.1.1.contDiffAt
  apply affine_independent (h.differentiableAt (by decide)) (h'.differentiableAt (by decide))
    _ ((ho.eventually_mem hx).mono he)
  rw [independent (hB hx) hf.1.1.contDiffAt hg.1.1.contDiffAt,hf.2.1,hg.2.1,hf.2.2,hg.2.2]
  norm_num

end Cone

end Heat.Helmholtz.Fiber
