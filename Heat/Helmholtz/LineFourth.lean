module

public import Heat.Helmholtz.LineChart

@[expose] public section

/-! Third-order contact implies fourth-order agreement and every higher prolongation. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber

variable {p u v t : Point} {q μ ν ρ : ℝ} {n : ℕ} {f g a b c d e j m l : germs p}

lemma Eigen.sub (hf : Eigen μ f) (hg : Eigen μ g) : Eigen μ (f-g) := by
  unfold Eigen at *
  rw [mul_sub,← hf,← hg]
  simp only [lap,diff_sub]
  ring

structure Initial (μ : Fin 3 → ℝ) (t : Point) (n : ℕ) (H : Fin 3 → germs p) : Prop where
  eigen : ∀ i, Eigen (μ i) (H i)
  van : ∀ i, H i ∈ vanish p n
  tan : ∀ i, diff t (H i) ∈ vanish p n

lemma Initial.data {μ : Fin 3 → ℝ} {H : Fin 3 → germs p} (h : Initial μ t n H) :
    Data t n H := ⟨fun i => (h.eigen i).trace (h.van i),h.van,h.tan⟩

lemma juxtapose (hf : Eigen μ a) (hg : Eigen ν b) (hh : Eigen ρ c)
    (ha : a ∈ vanish p n) (hb : b ∈ vanish p n) (hc : c ∈ vanish p n)
    (h₁ : diff t a ∈ vanish p n) (h₂ : diff t b ∈ vanish p n) (h₃ : diff t c ∈ vanish p n) :
    Initial ![μ,ν,ρ] t n ![a,b,c] := by
  constructor
  · intro i
    fin_cases i
    · exact hf
    · exact hg
    exact hh
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    exact hc
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  exact h₃

theorem order_step (h : Scaled u v t q) (he : grad c = m • grad a + l • grad b)
    (hr : grad j ⬝ᵥ (grad d ⨯₃ grad e) = 0)
    (hv : along u v (ev ∘ (grad a ⨯₃ grad b)) ≠ 0) (hp : transverse u v m l)
    (hd : Initial ![μ,ν,ρ] t (n+3) ![d-a,e-b,j-c]) :
    d-a ∈ vanish p (n+4) ∧ e-b ∈ vanish p (n+4) ∧ j-c ∈ vanish p (n+4) := by
  have ht := taylor_terms (n := n) m l he hr (hd.van 0) (hd.van 1) (hd.van 2)
  obtain ⟨h₁,h₂⟩ := prolong_terms (expand_eigen hd.eigen) hd.data.more.van ht
  have hu := raise_order h hd.data (down (down ht)) h₁ h₂ hv hp
  exact ⟨hu 0,hu 1,hu 2⟩

lemma data_of {A : Scalar} {B : Set Point} (h : EigenOn B A μ) (ho : IsOpen B) (hx : p ∈ B) (ha : AnalyticAt ℝ A p) :
    Eigen μ (atPoint ha) :=
  eigen_of ha ((ho.eventually_mem hx).mono h.2)

end Heat.Helmholtz.Line
