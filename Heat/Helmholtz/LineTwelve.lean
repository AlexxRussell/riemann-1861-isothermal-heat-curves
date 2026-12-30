module

public import Heat.Helmholtz.LineVariation

@[expose] public section

/-! A fixed three-jet leaves at most twelve real fourth-order parameters on the noncharacteristic branch. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p u v : Point} {μ ν ρ : ℝ} {a b c d e f m l : Scalar} {B : Set Point}
  {F : Labels → ℝ}

def Twelve (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ) (hg : Chart a b c m l u v p) :=
  let M := matrix ho hx ht hg
  let R := linearRead u v (normal u v) M
  FiniteDimensional ℝ (Residual M) ∧ Module.finrank ℝ (Residual M) ≤ 12 ∧
  (∀ d e f, ∀ hs : Triple B d e f μ ν ρ, Agree 3 a b c d e f p →
    input ho hx hs - input ho hx ht ∈ admissible M) ∧
  (∀ d e f d' e' f', ∀ hs : Triple B d e f μ ν ρ, ∀ hs' : Triple B d' e' f' μ ν ρ,
    Agree 3 a b c d e f p → Agree 3 a b c d' e' f' p →
    (R (input ho hx hs') = R (input ho hx hs) ↔ Agree 4 d e f d' e' f' p))

theorem twelve (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ)
    (hg : Chart a b c m l u v p) (hn : Symbol.IsNull u v) : Twelve ho hx ht hg := by
  have h := frame hn
  have hv := hg.along_ne (Reg.eigen_analytic ho ht.first _ hx) (Reg.eigen_analytic ho ht.second _ hx)
  obtain ⟨hfd,hb⟩ := dimension h hv hg.symb
  refine ⟨hfd,hb,fun _ _ _ hs => variation ho hx ht hs hg,?_⟩
  intro d e f d' e' f' hs hs' hj hj'
  have hm := (admissible _).sub_mem (variation ho hx ht hs' hg hj') (variation ho hx ht hs hg hj)
  rw [sub_sub_sub_cancel_right] at hm
  rw [← sub_eq_zero,← map_sub,agree_iff ho hx hs hs']
  exact read_iff h hv hg.symb hm

theorem graph_twelve (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b)
    (hn : Symbol.IsNull u v) (hv : Symbol.offHorizontal a b p u v)
    (hd : Symbol.pF u v a b F p ≠ 0) :
    ∃ h : Chart a b c (Bivariate.step e₁ F ∘ pair a b) (Bivariate.step e₂ F ∘ pair a b) u v p,
      Twelve ho hx ht h :=
  ⟨_,twelve ho hx ht (of_graph (Reg.eigen_analytic ho ht.first _ hx)
    (Reg.eigen_analytic ho ht.second _ hx) hf hg hv hd) hn⟩

end Heat.Helmholtz.Line
