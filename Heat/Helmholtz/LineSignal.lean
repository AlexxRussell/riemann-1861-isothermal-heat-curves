module

public import Heat.Helmholtz.LineLap

@[expose] public section

/-! Contraction in a null direction extracts the highest-order part of a prolonged determinant. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber

variable {p u v t : Point} {n : ℕ} {q : ℝ} {ι : Type*}

def ev (f : germs p) : ℂ := (evaluate p f : ℂ)

def contract (u v : Point) (B : ι × Fin 3 → ℂ) (i : ι) :=
  ∑ j, B (i,j) * leg u v (axis j)

def signal [Fintype ι] (u v : Point) (B : ι → ℂ) (n : ℕ) (H : ι → germs p) :=
  ∑ i, B i * sig u v n (H i)

structure Data (t : Point) (n : ℕ) (H : ι → germs p) : Prop where
  harmonic : ∀ i, TraceFree n (H i)
  van : ∀ i, H i ∈ vanish p n
  tan : ∀ i, diff t (H i) ∈ vanish p n

variable {H : ι → germs p}

lemma Data.more (h : Data t (n+1) H) :
    Data t n (expand H) :=
  ⟨fun i => (h.harmonic i.1).diff _,expand_order h.van,fun i => by
    rw [expand,comm t]
    exact lower (h.tan i.1) _⟩

variable [Fintype ι]

lemma signal_terms (u v : Point) (A : ι → germs p) (hh : ∀ i, H i ∈ vanish p n)
    (ht : terms A H ∈ vanish p (n+1)) :
    signal u v (ev ∘ A) n H = 0 := by
  have hz := sig_zero u v ht
  simp only [terms,sig_sum,sig_mul u v _ (hh _)] at hz
  exact hz

lemma contract_eq (h : Scaled u v t q) (hd : Data t (n+1) H) (B : ι × Fin 3 → ℂ) :
    signal u v (contract u v B) (n+1) H = (q:ℂ) * signal u v B n (expand H) := by
  simp only [signal,Fintype.sum_prod_type,Finset.mul_sum,contract,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [expand,mul_left_comm (q:ℂ),step h (hd.harmonic i) (hd.tan i)]
  ring

lemma contract_signal (h : Scaled u v t q) (hd : Data t (n+1) H)
    (B : ι × Fin 3 → ℂ) (hb : signal u v B n (expand H) = 0) :
    signal u v (contract u v B) (n+1) H = 0 := by
  rw [contract_eq h hd,hb,mul_zero]

def E₀ (M : ι × Fin 3 → germs p) (H : ι → germs p) := terms M (expand H)
def E₁ (M : ι × Fin 3 → germs p) (H : ι → germs p) := terms (expand M) (expand (expand H))
def E₂ (M : ι × Fin 3 → germs p) (H : ι → germs p) :=
  terms (expand (expand M)) (expand (expand (expand H)))

theorem extract_rows (h : Scaled u v t q) (hd : Data t (n+3) H)
    (A : ι × Fin 3 → germs p) (ht : E₀ A H ∈ vanish p (n+3))
    (h₁ : E₁ A H ∈ vanish p (n+2)) (h₂ : E₂ A H ∈ vanish p (n+1)) :
    signal u v (contract u v (ev ∘ A)) (n+3) H = 0 ∧
    signal u v (contract u v (contract u v (ev ∘ expand A))) (n+3) H = 0 ∧
    signal u v (contract u v (contract u v (contract u v (ev ∘ expand (expand A))))) (n+3) H = 0 := by
  refine ⟨contract_signal h hd _ (signal_terms u v A hd.more.van ht),?_,?_⟩
  · exact contract_signal h hd _ (contract_signal h hd.more _
      (signal_terms u v _ hd.more.more.van h₁))
  exact contract_signal h hd _ (contract_signal h hd.more _ (contract_signal h hd.more.more _
    (signal_terms u v _ hd.more.more.more.van h₂)))

end Heat.Helmholtz.Line
