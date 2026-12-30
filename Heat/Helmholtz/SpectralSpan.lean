module

public import Heat.Helmholtz.Partition

@[expose] public section

/-! An exact spectral span for basic Helmholtz modes. The coefficients of
the original triple are supported on the prescribed eigenvalue. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {a b c d : Scalar} {x : Point} {B : Set Point} {μ ν ρ σ : ℝ}

def Supported (B : Set Point) (a b c d : Scalar) (μ ν ρ σ : ℝ) : Prop :=
  ∃ u v k t : ℝ, u*(μ-σ) = 0 ∧ v*(ν-σ) = 0 ∧ σ*k = 0 ∧ t*(ρ-σ) = 0 ∧
    ∀ y ∈ B, d y = u*a y + v*b y + k + t*c y

def SimpleSpectrum (B : Set Point) (a b c : Scalar) (μ ν ρ : ℝ) : Prop :=
  ∀ σ : ℝ, ∀ d : Scalar,
    (EigenOn B d σ ∧ ∀ y ∈ B, Z a b d y = 0) ↔ Supported B a b c d μ ν ρ σ

lemma Supported.swap (h : Supported B b a c d ν μ ρ σ) : Supported B a b c d μ ν ρ σ := by
  obtain ⟨u,v,k,t,hu,hv,hk,ht,he⟩ := h
  exact ⟨v,u,k,t,hv,hu,hk,ht,fun y hy => by rw [he _ hy,add_comm (v*a y)]⟩

lemma basic_third (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hx : x ∈ B) :
    Z a b c x = 0 := by
  by_cases hh : regular a b x
  · exact Z_third (Reg.eigen_analytic ho h.third x hx) (h.rank x hx) hh
  have hz : tangent a b x = 0 := not_not.mp hh
  rw [Z,hz,map_zero]

lemma Supported.realize (e : Supported B a b c d μ ν ρ σ)
    (h : Triple B a b c μ ν ρ) (ho : IsOpen B) :
    EigenOn B d σ ∧ ∀ y ∈ B, Z a b d y = 0 := by
  obtain ⟨u,v,k,t,hu,hv,hk,ht,he⟩ := e
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have h₃ := Reg.eigen_analytic ho h.third
  let g := fun y => u*a y+v*b y+k
  have hg : AnalyticOnNhd ℝ g B := fun y hy =>
    ((analyticAt_const.mul (ha y hy)).add (analyticAt_const.mul (hb y hy))).add analyticAt_const
  have hf (y) (hy : y ∈ B) : d =ᶠ[𝓝 y] fun y => 1*g y+t*c y+0 := by
    filter_upwards [ho.mem_nhds hy] with x hx
    simp only [g,he x hx,one_mul,add_zero]
  have hd : AnalyticOnNhd ℝ d B := by
    intro y hy
    apply AnalyticAt.congr _ (hf y hy).symm
    exact ((analyticAt_const.mul (hg y hy)).add (analyticAt_const.mul (h₃ y hy))).add analyticAt_const
  refine ⟨⟨fun y hy => (hd y hy).contDiffAt.contDiffWithinAt,?_⟩,?_⟩
  · intro y hy
    rw [lap_congr (hf y hy),lap_affine (hg y hy).contDiffAt (h₃ y hy).contDiffAt,
      show laplacian g y = u*laplacian a y + v*laplacian b y from
        lap_affine (ha y hy).contDiffAt (hb y hy).contDiffAt u v k,
      h.first.2 y hy,h.second.2 y hy,h.third.2 y hy,he y hy]
    linear_combination a y * hu + b y * hv - hk + c y * ht
  intro y hy
  have hh := basic_third h ho hy
  rw [Z_scalar a b (h₃ y hy).differentiableAt] at hh
  rw [Z_scalar a b (hd y hy).differentiableAt,grad_congr (hf y hy),
    grad_affine (hg y hy).differentiableAt (h₃ y hy).differentiableAt,
    show gradient g y = u • gradient a y + v • gradient b y from
      grad_affine (ha y hy).differentiableAt (hb y hy).differentiableAt u v k,
    one_smul,add_dotProduct,smul_dotProduct,hh,smul_zero,add_zero,tangent,
    add_dotProduct,smul_dotProduct,smul_dotProduct,dot_self_cross,dot_cross_self]
  simp

def generator (a b c : Scalar) (μ ν σ : ℝ) : Scalar :=
  if μ = σ then a else if ν = σ then b else c

lemma Supported.pencil (hs : Supported B a b c d μ ν ρ σ) (h : Triple B a b c μ ν ρ) :
    ∃ t k : ℝ, σ*k = 0 ∧ ∀ y ∈ B, d y = t*generator a b c μ ν σ y + k := by
  obtain ⟨u,v,k,t,hu,hv,hk,ht,he⟩ := hs
  by_cases h₁ : μ = σ
  · subst σ
    have hv' := (mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr h.distinct.1.symm)
    have ht' := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr h.distinct.2.1.symm)
    exact ⟨u,k,hk,fun y hy => by simp [generator,he y hy,hv',ht']⟩
  have hu' := (mul_eq_zero.mp hu).resolve_right (sub_ne_zero.mpr h₁)
  by_cases h₂ : ν = σ
  · subst σ
    have ht' := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr h.distinct.2.2.symm)
    exact ⟨v,k,hk,fun y hy => by simp [generator,h₁,he y hy,hu',ht']⟩
  have hv' := (mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr h₂)
  exact ⟨t,k,hk,fun y hy => by simp [generator,h₁,h₂,he y hy,hu',hv',add_comm]⟩

lemma SimpleSpectrum.three_modes (hs : SimpleSpectrum B a b c μ ν ρ)
    (h : Triple B a b c μ ν ρ) (g : Fin 3 → Scalar) (he : ∀ i, EigenOn B (g i) σ)
    (hz : ∀ i, ∀ y ∈ B, Z a b (g i) y = 0) :
    ∃ r : Fin 3 → ℝ, (∃ i, r i ≠ 0) ∧ ∃ k : ℝ, σ*k = 0 ∧
      ∀ y ∈ B, ∑ i, r i*g i y = k := by
  obtain ⟨u,k,hk,hu⟩ := ((hs σ _).mp ⟨he 0,hz 0⟩).pencil h
  obtain ⟨v,l,hl,hv⟩ := ((hs σ _).mp ⟨he 1,hz 1⟩).pencil h
  by_cases hn : u = 0
  · refine ⟨![1,0,0],⟨0,one_ne_zero⟩,k,hk,fun y hy => ?_⟩
    simp [Fin.sum_univ_succ,hu y hy,hn]
  refine ⟨![v,-u,0],⟨1,neg_ne_zero.mpr hn⟩,v*k-u*l,?_,fun y hy => ?_⟩
  · linear_combination v * hk - u * hl
  simp [Fin.sum_univ_succ,hu y hy,hv y hy]
  ring

end Heat.Helmholtz.Fiber
