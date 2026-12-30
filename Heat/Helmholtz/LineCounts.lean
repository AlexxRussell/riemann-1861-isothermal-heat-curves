module

public import Heat.Helmholtz.LineLayer

@[expose] public section

/-! The low-order residuals have respectively one, three and five real coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber (Scaled)

variable {p u v t : Point} {q : ℝ} {n : ℕ} {ι : Type*} [Fintype ι]
  {H : ι → germs p} {A : ι × Fin 3 → germs p}

lemma full_zero (h : Scaled u v t q) (hd : Data t (n+1) H)
    (ht : E₀ A H ∈ vanish p (n+1)) : signal u v (W₀ u v A) (n+1) H = 0 :=
  contract_signal h hd _ (signal_terms u v A hd.more.van ht)

lemma full_one (h : Scaled u v t q) (hd : Data t (n+2) H)
    (ht : E₁ A H ∈ vanish p (n+1)) : signal u v (W₁ u v A) (n+2) H = 0 :=
  contract_signal h hd _ (contract_signal h hd.more _
    (signal_terms u v (expand A) hd.more.more.van ht))

lemma last_zero (h : Scaled u v t q) (hd : Data t 0 H)
    (ht : E₀ A H ∈ vanish p 0) (hi : (signal u v (W₀ u v A) 0 H).im = 0) :
    signal u v (W₀ u v A) 0 H = 0 :=
  Complex.ext (signal_real h hd A ht) hi

lemma last_one (h : Scaled u v t q) (hd : Data t 1 H)
    (ht : E₁ A H ∈ vanish p 0) (hi : (signal u v (W₁ u v A) 1 H).im = 0) :
    signal u v (W₁ u v A) 1 H = 0 :=
  Complex.ext (contract_real h hd _ (signal_real h hd.more (expand A) ht)) hi

lemma last_two (h : Scaled u v t q) (hd : Data t 2 H)
    (ht : E₂ A H ∈ vanish p 0) (hi : (signal u v (W₂ u v A) 2 H).im = 0) :
    signal u v (W₂ u v A) 2 H = 0 :=
  Complex.ext (contract_real h hd _ (contract_real h hd.more _
    (signal_real h hd.more.more (expand (expand A)) ht))) hi

end Heat.Helmholtz.Line
