module

public import Heat.Helmholtz.WitnessAlong

@[expose] public section

/-! Directional derivatives of the Gram matrix along a scaled tangent field on an affine slice. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}
variable {W : Point → Point} {s ρ P Q M N : Scalar} {i j : Fin 3}

structure Slice (U : Set Point) (a b : Scalar) (W : Point → Point) (ρ : Scalar) : Prop where
  left : ∀ x, AnalyticAt ℝ a x
  right : ∀ x, AnalyticAt ℝ b x
  analytic : ∀ x, AnalyticAt ℝ ρ x
  scale : ∀ x ∈ U, tangent a b x = ρ x • W x
  stays : ∀ x ∈ U, ∀ t : ℝ, x + t • W x ∈ U

lemma Slice.all (ha : ∀ x, AnalyticAt ℝ a x) (hb : ∀ x, AnalyticAt ℝ b x) :
    Slice univ a b (tangent a b) (fun _ => 1) :=
  ⟨ha,hb,fun _ => analyticAt_const,fun _ _ => by rw [one_smul],fun _ _ _ => mem_univ _⟩

lemma Slice.D_eq (h : Slice U a b W ρ) (hx : x ∈ U)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (he : ∀ y ∈ U, f y = g y) :
    D (W x) f x = D (W x) g x := by
  have hh : (fun t : ℝ => f (x + t • W x)) = (fun t : ℝ => g (x + t • W x)) :=
    funext fun t => he _ (h.stays x hx t)
  have hd := D_line (W x) hf
  rw [hh] at hd
  exact hd.unique (D_line (W x) hg)

lemma Slice.derivative (h : Slice U a b W ρ) (hx : x ∈ U)
    {H : Point → Point} (hH : AnalyticAt ℝ H x) (hg : AnalyticAt ℝ g x)
    (he : ∀ y ∈ U, H y i = g y) :
    Z a b H x i = ρ x * D (W x) g x := by
  change D (tangent a b x) H x i = _
  rw [h.scale _ hx,D_vec_smul,Pi.smul_apply,smul_eq_mul,←D_coord _ hH i,
    h.D_eq hx (anaCoord hH i) hg he]

lemma Slice.first (h : Slice U a b W ρ)
    (hg : ∀ y ∈ U, Flows.gram a b y i = f y) (hf : Along W f g) (x) (hx : x ∈ U) :
    Helmholtz.first a b x i = ρ x * g x := by
  rw [Helmholtz.first,h.derivative hx (anaGram (h.left x) (h.right x)) (hf.ana x) hg,hf.slope]

lemma Slice.second (h : Slice U a b W ρ) (hx : x ∈ U)
    (hg : ∀ y ∈ U, Flows.gram a b y i = f y) (hf : Along W f g) (hk : Along W g P) :
    Helmholtz.second a b x i = ρ x * (D (W x) ρ x * g x + ρ x * P x) := by
  have he : ∀ y ∈ U, Helmholtz.first a b y i = ρ y * g y := h.first hg hf
  rw [Helmholtz.second,h.derivative hx (anaFirst (h.left x) (h.right x))
    (show AnalyticAt ℝ (fun y => ρ y * g y) x from (h.analytic x).mul (hk.ana x)) he,
    D_mul _ (h.analytic x) (hk.ana x),hk.slope]

end Heat.Helmholtz.Witness
