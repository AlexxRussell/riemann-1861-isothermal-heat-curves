module

public import Heat.Flows.TranslateSpanning

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

lemma signal_nonzero (hi : IsOpen I) (ht : I.Nonempty) (hk : k ≠ 0)
    (hy : γ ≠ 0 ∨ δ ≠ 0) :
    ∃ r ∈ I, γ + exp (k*r)*δ ≠ 0 := by
  by_contra! h
  obtain ⟨t,hu⟩ := ht
  have he : ∀ᶠ s in 𝓝 t, -γ + s*0 = exp (k*s)*(δ+s*0) := by
    filter_upwards [hi.eventually_mem hu] with s hs
    linear_combination -h s hs
  obtain ⟨h₁,_,h₂,_⟩ := independent hk he
  exact hy.elim (fun hn => hn (neg_eq_zero.mp h₁)) (· h₂)

def signal (k α β γ δ t r : ℝ) :=
  exp (k*t)*(α+t*β)*(γ+exp (k*r)*δ) - (γ+exp (k*t)*δ)*(exp (k*r)*(α+r*β))

lemma signal_iff (hi : IsOpen I) (ht : I.Nonempty) (hk : k ≠ 0) :
    (∃ t ∈ I, ∃ r ∈ I, signal k α β γ δ t r ≠ 0) ↔
      (α ≠ 0 ∨ β ≠ 0) ∧ (γ ≠ 0 ∨ δ ≠ 0) ∧ (β ≠ 0 ∨ γ ≠ 0) := by
  constructor
  · rintro ⟨t,_,r,_,he⟩
    unfold signal at he
    refine ⟨?_,?_,?_⟩
    · by_contra! hz
      simp [hz.1,hz.2] at he
    · by_contra! hz
      simp [hz.1,hz.2] at he
    by_contra! hz
    apply he
    rw [hz.1,hz.2]
    ring
  rintro ⟨hx,hy,hz⟩
  obtain ⟨r,hr,hn⟩ := signal_nonzero hi ht hk hy
  by_contra! h
  let Y := γ+exp (k*r)*δ
  let X := exp (k*r)*(α+r*β)
  have he : ∀ᶠ s in 𝓝 r, γ*X + s*0 = exp (k*s)*((α*Y-δ*X)+s*(β*Y)) := by
    filter_upwards [hi.eventually_mem hr] with s hs
    unfold X Y
    have h₁ := h s hs r hr
    unfold signal at h₁
    linear_combination -h₁
  obtain ⟨h₁,_,h₂,h₃⟩ := independent hk he
  have hb := (mul_eq_zero.mp h₃).resolve_right hn
  have hg := hz.resolve_left (not_not.mpr hb)
  have hv := (mul_eq_zero.mp h₁).resolve_left hg
  rw [hv,mul_zero,sub_zero] at h₂
  exact (hx.resolve_right (not_not.mpr hb)) ((mul_eq_zero.mp h₂).resolve_right hn)

end Translation
end Transnormal
end Heat.Flows
