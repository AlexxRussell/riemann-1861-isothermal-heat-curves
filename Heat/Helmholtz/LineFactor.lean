module

public import Heat.Helmholtz.LineEll

@[expose] public section

/-! The common tangent factor drops out of the three rows away from characteristic directions. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber

variable {p u v t : Point} {q : ℝ} {n : ℕ} {ι : Type*}

def tensor (w : ι → germs p) (V : Fin 3 → germs p) (i : ι × Fin 3) := w i.1 * V i.2

def along (u v : Point) (B : Fin 3 → ℂ) := ∑ j, B j * leg u v (axis j)

variable [Fintype ι] (u v : Point) (n : ℕ) (w : ι → germs p)
  (V : Fin 3 → germs p) (H : ι → germs p)

lemma weight_zero :
    signal u v (contract u v (ev ∘ tensor w V)) n H =
      signal u v (ev ∘ w) n H * along u v (ev ∘ V) := by
  simp only [signal,contract,along,Function.comp_apply,tensor,ev_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma weight_one :
    signal u v (contract u v (ell u v ∘ tensor w V)) n H =
      signal u v (ell u v ∘ w) n H * along u v (ev ∘ V) +
        signal u v (ev ∘ w) n H * along u v (ell u v ∘ V) := by
  simp only [signal,contract,along,Function.comp_apply,tensor,ell_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma weight_two :
    signal u v (contract u v (square u v ∘ tensor w V)) n H =
      signal u v (square u v ∘ w) n H * along u v (ev ∘ V) +
        signal u v (ell u v ∘ w) n H * (2 * along u v (ell u v ∘ V)) +
        signal u v (ev ∘ w) n H * along u v (square u v ∘ V) := by
  simp only [signal,contract,along,Function.comp_apply,tensor,square_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {u v n H w V}

def W₀ (u v : Point) (A : ι × Fin 3 → germs p) :=
  contract u v (ev ∘ A)

def W₁ (u v : Point) (A : ι × Fin 3 → germs p) :=
  contract u v (contract u v (ev ∘ expand A))

def W₂ (u v : Point) (A : ι × Fin 3 → germs p) :=
  contract u v (contract u v (contract u v (ev ∘ expand (expand A))))

lemma remove_rows (hv : along u v (ev ∘ V) ≠ 0)
    (h₀ : signal u v (W₀ u v (tensor w V)) n H = 0)
    (h₁ : signal u v (W₁ u v (tensor w V)) n H = 0)
    (h₂ : signal u v (W₂ u v (tensor w V)) n H = 0) :
    signal u v (ev ∘ w) n H = 0 ∧
    signal u v (ell u v ∘ w) n H = 0 ∧
    signal u v (square u v ∘ w) n H = 0 := by
  unfold W₀ at h₀
  unfold W₁ at h₁
  unfold W₂ at h₂
  rw [weight_zero] at h₀
  have z₀ := (mul_eq_zero.mp h₀).resolve_right hv
  rw [contract_ell,weight_one,z₀,zero_mul,add_zero] at h₁
  have z₁ := (mul_eq_zero.mp h₁).resolve_right hv
  rw [contract_square,weight_two,z₀,z₁,zero_mul,zero_mul,add_zero,add_zero] at h₂
  exact ⟨z₀,z₁,(mul_eq_zero.mp h₂).resolve_right hv⟩

theorem remove_tangent (h : Scaled u v t q) (hd : Data t (n+3) H)
    (ht : E₀ (tensor w V) H ∈ vanish p (n+3))
    (he : E₁ (tensor w V) H ∈ vanish p (n+2))
    (hf : E₂ (tensor w V) H ∈ vanish p (n+1))
    (hv : along u v (ev ∘ V) ≠ 0) :
    signal u v (ev ∘ w) (n+3) H = 0 ∧
    signal u v (ell u v ∘ w) (n+3) H = 0 ∧
    signal u v (square u v ∘ w) (n+3) H = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := extract_rows h hd _ ht he hf
  exact remove_rows hv h₀ h₁ h₂

end Heat.Helmholtz.Line
