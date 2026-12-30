module

public import Heat.Helmholtz.LineUnique

@[expose] public section

/-! A scalar zeroth-order equation gives the real part of the corresponding null contraction. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Complex
open Fiber (Scaled)

variable {p u v t : Point} {q : ℝ} {n : ℕ} {ι : Type*} {f : germs p}
  {H : ι → germs p}

lemma real_step (h : Scaled u v t q) (ht : diff t f ∈ vanish p 0) (w : Point) :
    (leg u v w * sig u v 0 f).re = q * evaluate p (diff w f) := by
  rw [resolve h w,eval_zero ht]
  simp [leg,sig]

variable [Fintype ι]

lemma signal_real (h : Scaled u v t q) (hd : Data t 0 H)
    (A : ι × Fin 3 → germs p) (ht : terms A (expand H) ∈ vanish p 0) :
    (signal u v (contract u v (ev ∘ A)) 0 H).re = 0 := by
  calc
    _ = q * evaluate p (terms A (expand H)) := by
      simp only [signal,contract,Function.comp_apply,ev,terms,Fintype.sum_prod_type,map_sum,
        Finset.sum_mul,Finset.mul_sum,Complex.re_sum,map_mul,expand]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,real_step h (hd.tan i)]
      ring
    _ = 0 := by rw [eval_zero ht,mul_zero]

lemma contract_real (h : Scaled u v t q) (hd : Data t (n+1) H)
    (B : ι × Fin 3 → ℂ) (hb : (signal u v B n (expand H)).re = 0) :
    (signal u v (contract u v B) (n+1) H).re = 0 := by
  rw [contract_eq h hd,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,hb,mul_zero]

theorem low_raise {V y : Fin 3 → germs p} {a b : germs p}
    (h : Scaled u v t q) (hd : Data t n y)
    (hv : along u v (ev ∘ V) ≠ 0) (hp : transverse u v a b)
    (h₀ : signal u v (W₀ u v (tensor (row a b) V)) n y = 0)
    (h₁ : signal u v (W₁ u v (tensor (row a b) V)) n y = 0)
    (h₂ : signal u v (W₂ u v (tensor (row a b) V)) n y = 0) :
    ∀ i, y i ∈ vanish p (n+1) := by
  obtain ⟨g₀,g₁,g₂⟩ := remove_rows hv h₀ h₁ h₂
  exact fun i => complete h (hd.harmonic i) (hd.van i) (hd.tan i) (solve hp g₀ g₁ g₂ i)

end Heat.Helmholtz.Line
