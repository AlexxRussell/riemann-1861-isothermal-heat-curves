module

public import Heat.Helmholtz.NullConverse

@[expose] public section

/-! The noncharacteristic condition on the null direction holds on a dense open set. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b c : Scalar} {B : Set Point} {α β d γ μ ν ρ : ℝ} {h : ℂ → ℂ}

theorem Form.noncharacteristic (hf : Form B a b c α β d γ h) (ho : IsOpen B)
    (hx : x ∈ B) (hn : a x ≠ 0) : Noncharacteristic a b x := by
  intro he
  have h₀ : tangent a b x 0 = 0 := by simpa using congrArg Complex.re he
  have h₁ : tangent a b x 1 = 0 := by simpa using congrArg Complex.im he
  have ht := hf.triple ho
  have hr := regular_product (γ := γ) (ht.rank _ hx)
    (Reg.eigen_analytic ho ht.first _ hx).differentiableAt
    (Reg.eigen_analytic ho ht.second _ hx).differentiableAt ((ho.eventually_mem hx).mono hf.third)
  have hw : gradient a x 2 = α*a x := by
    have ha : a =ᶠ[𝓝 x] firstMode α h := (ho.eventually_mem hx).mono hf.first
    rw [grad_congr ha,hf.first _ hx]
    exact coord_two ..
  have hd : gradient a x ⬝ᵥ tangent a b x = 0 := dot_self_cross _ _
  rw [dot₃,h₀,h₁,hw,mul_zero,mul_zero,zero_add,zero_add] at hd
  have h₂ := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hf.distinct.ne.1 hn)
  apply hr
  change tangent a b x = 0
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem Form.ordinary (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : B.Nonempty) :
    Generic B (fun x => Noncharacteristic a b x ∧ Seed a b c (graph γ) x) := by
  have hu := generic_nonzero ho hc (Reg.eigen_analytic ho (hf.triple ho).first)
    (varying_witness (hf.rank ho hc hn).1.1)
  exact hu.imp fun _ hx hy => ⟨hf.noncharacteristic ho hx hy,hf.seed ho hx⟩

def ConstantLine (B : Set Point) (a b c : Scalar) (μ ν ρ : ℝ) : Prop :=
  Triple B a b c μ ν ρ ∧ RankCase B a b c 3 ∧
    ∃ x ∈ B, Noncharacteristic a b x ∧ ∃ F, Seed a b c F x

/-- The constant-line branch with the additional Wirtinger condition is
precisely the holomorphic product family. This includes every open convex
domain and the entire space. -/
theorem constant_line_iff (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hs : ConnectedSlices B) :
    ConstantLine B a b c μ ν ρ ↔
      ∃ α β d γ l, α^2 = μ ∧ β^2 = ν ∧ (α+β)^2 = ρ ∧ Form B a b c α β d γ l := by
  constructor
  · rintro ⟨ht,hr,x,hx,_,F,hf⟩
    exact classify ho hc hs ht hr hx hf
  rintro ⟨α,β,d,γ,l,rfl,rfl,rfl,hf⟩
  obtain ⟨x,hx,hx',he⟩ := (hf.ordinary ho hc hn).witness hn
  exact ⟨hf.triple ho,hf.rank ho hc hn,x,hx,hx',_,he⟩

end Heat.Helmholtz.Null
