module

public import Heat.Helmholtz.NullGraph

@[expose] public section

/-! Both directions of the constant-line classification, with independent rescalings. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b c : Scalar} {B : Set Point} {α β d γ μ ν ρ : ℝ} {h : ℂ → ℂ}

lemma Form.null (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    hermitian a b (graph γ) x = 0 := by
  obtain ⟨hp,hq,hr⟩ := graph_hess γ (pair a b x)
  simp only [hermitian,hp,hq,hr,hf.mode_ratio ho hx,Null.factor,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_zero]
  ring

lemma Form.root (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    polynomial a b (graph γ) x = 0 := by
  have ha := Reg.eigen_analytic ho (hf.triple ho).first _ hx
  have hb := Reg.eigen_analytic ho (hf.triple ho).second _ hx
  have h₁ : step e₁ (graph γ) ∘ pair a b =ᶠ[𝓝 x] fun y => γ*b y := by
    rw [graph_first]
    exact EventuallyEq.rfl
  have h₂ : step e₂ (graph γ) ∘ pair a b =ᶠ[𝓝 x] fun y => γ*a y := by
    rw [graph_second]
    exact EventuallyEq.rfl
  rw [polynomial,E_real_scale hb h₁,E_real_scale ha h₂,E₂_real_scale ha h₂,E₂_real_scale hb h₁,
    hf.mode_ratio ho hx,hf.second_ratio ho hx]
  ring

theorem Form.seed (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    Seed a b c (graph γ) x := by
  refine ⟨graph_analytic _ _,(ho.eventually_mem hx).mono hf.third,?_,hf.horizontal_ne ho hx,
    (ho.eventually_mem hx).mono (fun _ hy => hf.root ho hy),(ho.eventually_mem hx).mono (fun _ hy => hf.null ho hy),
    (ho.eventually_mem hx).mono (fun _ hy => hf.wirtinger ho hy)⟩
  obtain ⟨hp,hq,hr⟩ := graph_hess γ (pair a b x)
  simp [detH,hp,hq,hr,hf.factor]

end Heat.Helmholtz.Null
