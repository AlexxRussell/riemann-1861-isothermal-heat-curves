module

public import Heat.Flows.TransRadial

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

variable {g μ η : ℝ → ℝ} {S : Set Labels}

structure Orthogonal (B : Set Point) (a b : Scalar) (g μ η : ℝ → ℝ) : Prop where
  dom : IsOpen B
  first : AnalyticOnNhd ℝ a B
  second : AnalyticOnNhd ℝ b B
  reg : ∀ y ∈ B, regular a b y
  unit : ∀ y ∈ B, gradient a y ⬝ᵥ gradient a y = 1
  perpendicular : ∀ y ∈ B, gradient a y ⬝ᵥ gradient b y = 0
  firstLap : ∀ y ∈ B, laplacian a y = g (a y)
  secondLap : ∀ y ∈ B, laplacian b y = μ (a y) * b y + η (a y)
  varies : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank a b U y = 2

lemma Orthogonal.chart (h : Orthogonal B a b g μ η) :
    LineChart B a b axis vertical (driftLaw g μ η) 0 := by
  refine ⟨h.dom,h.first,h.second,h.reg,?_,h.varies⟩
  intro y hy
  refine ⟨gradient b y ⬝ᵥ gradient b y,?_,?_⟩
  · apply three_coords <;>
      simp only [axis,gram,vertical,Split.last,cons_val,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,h.unit _ hy,h.perpendicular _ hy,mul_zero,add_zero,zero_add,mul_one]
  rw [Pi.zero_apply,smul_zero,add_zero,drift,pair,h.firstLap _ hy,h.secondLap _ hy]
  rfl

def Solutions (B : Set Point) (I : Set ℝ) (a b : Scalar) (g μ η : ℝ → ℝ) (u : ℝ → Scalar) :=
  ∃ L M, Good (a '' B) I L ∧ Good (a '' B) I M ∧ evolution (a '' B) I g μ η L M ∧
    Snapshot.Agrees B I u (profile a b L M)

/-- The plane, sphere and separable circular cylinder all satisfy this
system, with the appropriate one-dimensional drift and potential. -/
theorem Orthogonal.classification (h : Orthogonal B a b g μ η) (hc : IsPreconnected B)
    (hi : IsOpen I) (he : Six.Pencil.Fits B a b E) :
    solves B E I u ↔ Solutions B I a b g μ η u := by
  rw [Transnormal.classification h.chart hc hi he,Solutions]
  refine exists_congr (fun L => exists_congr (fun M => and_congr_right
    (fun hl => and_congr_right (fun hm => and_congr_left (fun _ => ?_)))))
  have ho := (image h.chart hc).1
  rw [← fst_image a b] at hl hm ⊢
  exact law_iff ho hl hm

abbrev Plane (B : Set Point) (a b : Scalar) (μ η : ℝ) :=
  Orthogonal B a b (fun _ => 0) (fun _ => μ) (fun _ => η)

abbrev Sphere (B : Set Point) (a b : Scalar) (μ η : ℝ) :=
  Orthogonal B a b (fun r => 2/r) (fun r => μ/r^2) (fun r => η/r^2)

abbrev Cylinder (B : Set Point) (a b : Scalar) (μ₁ μ₂ η₁ η₂ : ℝ) :=
  Orthogonal B a b (fun r => 1/r) (fun r => μ₁/r^2 + μ₂) (fun r => η₁/r^2 + η₂)

end Transnormal
end Heat.Flows
