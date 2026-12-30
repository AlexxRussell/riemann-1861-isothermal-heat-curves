module

public import Heat.Helmholtz.ConeBasis

@[expose] public section

/-! For each new eigenvalue every nonzero linear combination of the two
fundamental modes gives a class-five triple, and these exhaust the class
over the specified pair. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Cone

open Weighted

variable {B : Set Point} {x : Point} {f g : ℝ → ℝ} {σ : ℝ}


variable {u : Scalar}

lemma varied {a b : Scalar} (ho : IsOpen B) (h : Active B a b) : ¬ Constant B a := by
  obtain ⟨x,hx,hr⟩ := h
  rintro ⟨k,hk⟩
  have he : a =ᶠ[𝓝 x] fun _ => k := (ho.eventually_mem hx).mono hk
  have hz : gradient a x = 0 := by
    rw [grad_congr he]
    funext i
    simp [gradient,coordinate]
  exact hr (by simp [hz])

lemma first_order (hf : Oscillator σ f) {k z : ℝ} (hn : σ ≠ 2*k^2)
    (he : deriv f =ᶠ[𝓝 z] fun t => k*f t) : f z = 0 ∧ deriv f z = 0 := by
  have ha := he.deriv_eq
  rw [(((hf.1.differentiable (by decide) z).hasDerivAt).const_mul k).deriv] at ha
  have hh : deriv f z = k*f z := he.self_of_nhds
  have hm : (σ-2*k^2)*f z = 0 := by
    linear_combination -hf.2 z + 2 * ha + (2*k) * hh
  have hz := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hn)
  exact ⟨hz,by rw [hh,hz,mul_zero]⟩

lemma triple (ho : IsOpen B) (hB : B ⊆ upper) (h₀ : σ ≠ 0) (h₂ : σ ≠ 2)
    (hf : Oscillator σ f) (he : ∀ y ∈ B, u y = mode f y) :
    Triple B H (mode exp) u 0 2 σ := by
  have hu := (synthesis (u:=u) ho hB hf (mul_zero σ) (by simpa using he)).1
  refine ⟨⟨by norm_num,h₀.symm,h₂.symm⟩,eig_H hB,exp_mode.eigen hB,hu,?_⟩
  intro p hp
  have h : u =ᶠ[𝓝 p] mode f := (ho.eventually_mem hp).mono he
  rw [planeRank,grad_congr h]
  exact plane (hB hp) hf.1.contDiffAt

lemma classify (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper) (hx : x ∈ B)
    (h₀ : σ ≠ 0) (h₂ : σ ≠ 2)
    (hf : Oscillator σ f) (he : ∀ y ∈ B, u y = mode f y)
    (hn : ¬ (f (s x) = 0 ∧ deriv f (s x) = 0)) :
    Belongs B H (mode exp) u .three := by
  have ht := triple ho hB h₀ h₂ hf he
  have ha : Active B H (mode exp) := ⟨x,hx,submersion (hB hx)⟩
  have hδ (p) (hp : p ∈ B) : gradient u p = gradient (mode f) p :=
    grad_congr ((ho.eventually_mem hp).mono he)
  have hb : Active B (mode exp) u := by
    by_contra hh
    apply hn
    apply first_order hf (k:=1) (by simpa using h₂)
    filter_upwards [(s_open ho).mem_nhds (mem_image_of_mem s hx)] with z hz
    obtain ⟨p,hp,rfl⟩ := hz
    by_contra hm
    apply hh ⟨p,hp,?_⟩
    rw [regular,hδ p hp]
    apply (independent (hB hp) exp_mode.1.contDiffAt hf.1.contDiffAt).mpr
    rw [Real.deriv_exp,← mul_sub]
    exact mul_ne_zero (exp_pos _).ne' (sub_ne_zero.mpr (by simpa using hm))
  have hd : Active B u H := by
    by_contra hh
    apply hn
    apply first_order hf (k:=0) (by simpa using h₀)
    filter_upwards [(s_open ho).mem_nhds (mem_image_of_mem s hx)] with z hz
    obtain ⟨p,hp,rfl⟩ := hz
    by_contra hm
    apply hh ⟨p,hp,?_⟩
    apply regular_swap
    rw [regular,hδ p hp]
    exact (independent_H (hB hp) hf.1.contDiffAt).mpr (by simpa using hm)
  refine ⟨⟨varied ho ha,varied ho hb,varied ho hd⟩,⟨ha,hb,hd⟩,?_⟩
  obtain ⟨p,hp,hp'⟩ := (generic_computes ht ho hc).witness ⟨x,hx⟩
  exact (hp' ha).2.symm.trans (rank ho hB hp).1

theorem class_iff (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper) (hx : x ∈ B)
    (h₀ : σ ≠ 0) (h₂ : σ ≠ 2) (hf : Initial σ (s x) 2 f) (hg : Initial σ (s x) 3 g) :
    (Triple B H (mode exp) u 0 2 σ ∧ Belongs B H (mode exp) u .three) ↔
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y ∈ B, u y = a * mode f y + b * mode g y := by
  constructor
  · rintro ⟨h,h'⟩
    have hz (p) (hp : p ∈ B) := Z_third (Reg.eigen_analytic ho h.third p hp)
      (h.rank p hp) (submersion (hB hp))
    obtain ⟨a,b,c,hc,he⟩ := complete ho hc hB hx hf hg h.third hz
    obtain rfl := (mul_eq_zero.mp hc).resolve_left h₀
    simp only [add_zero] at he
    refine ⟨a,b,?_,he⟩
    by_contra! hm
    exact h'.1.2.2 ⟨0,by simpa [hm.1,hm.2] using he⟩
  rintro ⟨a,b,hn,he⟩
  have hm := hf.1.linear hg.1 a b
  have he' : ∀ y ∈ B, u y = mode (fun t => a*f t+b*g t) y := by
    intro y hy
    rw [he y hy]
    unfold mode
    ring
  refine ⟨triple ho hB h₀ h₂ hm he',classify ho hc hB hx h₀ h₂ hm he' ?_⟩
  rw [initial_derivative hf hg,hf.2.1,hg.2.1]
  rintro ⟨h,h'⟩
  rcases hn with ha|hb
  · exact ha (by linarith)
  exact hb (by linarith)

end Cone

end Heat.Helmholtz.Fiber
