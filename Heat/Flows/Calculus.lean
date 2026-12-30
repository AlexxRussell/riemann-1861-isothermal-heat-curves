module

public import Heat.Flows.Rank
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Coordinate calculus for real Helmholtz modes and the heat equation.
All derivatives use the same ordinary coordinate lines as the sextic theorem. -/

noncomputable section
open Real Matrix
namespace Heat.Flows

open scoped Topology

/-- Differentiate a scalar expression using only the one-variable chain and product rules. -/
macro "compute_derivative" : tactic =>
  `(tactic|
    (apply HasDerivAt.congr_deriv
     · repeat' first
       | exact hasDerivAt_const _ _
       | exact hasDerivAt_id' _
       | apply HasDerivAt.fun_add
       | apply HasDerivAt.fun_sub
       | apply HasDerivAt.fun_pow
       | apply HasDerivAt.fun_mul
       | apply HasDerivAt.div_const
       | apply HasDerivAt.fun_neg
       | apply HasDerivAt.exp
       | apply HasDerivAt.sin
       | apply HasDerivAt.cos
     · norm_num [npowRec] <;> ring))

def EigenOn (B : Set Point) (f : Scalar) (μ : ℝ) : Prop :=
  ContDiffOn ℝ 2 f B ∧ ∀ x ∈ B, laplacian f x = μ * f x

def Eigen (f : Scalar) (μ : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ x, laplacian f x = μ * f x

lemma Eigen.onSet {f : Scalar} {μ : ℝ} (h : Eigen f μ) (B : Set Point) :
    EigenOn B f μ := ⟨h.1.contDiffOn, fun x _ => h.2 x⟩

def planeRank (a b c : Scalar) (x : Point) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ
    {gradient a x, gradient b x, gradient c x}) = 2

structure Triple (B : Set Point) (a b c : Scalar) (μ₁ μ₂ μ₃ : ℝ) : Prop where
  distinct : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃
  first : EigenOn B a μ₁
  second : EigenOn B b μ₂
  third : EigenOn B c μ₃
  rank : ∀ x ∈ B, planeRank a b c x

/-- Time is the first argument. -/
def Caloric (u : ℝ → Scalar) : Prop :=
  (∀ t, ContDiff ℝ 2 (u t)) ∧
  ∀ t x, HasDerivAt (fun s => u s x) (laplacian (u t) x) t

def Spanning (u : ℝ → Scalar) (I : Set ℝ) (x : Point) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ ((fun t => gradient (u t) x) '' I)) = 2

theorem rank_of_regular {a b : Scalar} {x : Point} (h : regular a b x) :
    Module.finrank ℝ (Submodule.span ℝ {gradient a x, gradient b x}) = 2 := by
  have h' := finrank_span_eq_card (crossProduct_ne_zero_iff_linearIndependent.mp h)
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h'
  exact h'

theorem plane_of_regular {a b c : Scalar} {x : Point} (hab : regular a b x)
    {r s : ℝ} (hc : gradient c x = r • gradient a x + s • gradient b x) :
    planeRank a b c x := by
  have hm : gradient c x ∈ Submodule.span ℝ {gradient a x,gradient b x} := by
    rw [hc]
    exact Submodule.add_mem _ (Submodule.smul_mem _ r (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ s (Submodule.subset_span (by simp)))
  unfold planeRank
  rw [Set.pair_comm (gradient b x), Set.insert_comm, Submodule.span_insert_eq_span hm]
  exact rank_of_regular hab

lemma partial_formula {f : Scalar} (hf : Differentiable ℝ f) (i : Fin 3) (x : Point) :
    HasDerivAt (fun t => f (Function.update x i t))
      (fderiv ℝ f x (Pi.single i 1)) (x i) := by
  have h := (hf (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt
    (x i) (hasDerivAt_update x i (x i))
  simpa only [Function.update_eq_self, Function.comp_def] using h

lemma partial_exists {f : Scalar} (hf : Differentiable ℝ f) (i : Fin 3) (x : Point) :
    HasDerivAt (fun t => f (Function.update x i t)) (coordinate i f x) (x i) :=
  (partial_formula hf i x).congr_deriv (partial_formula hf i x).deriv.symm

lemma partial_smooth {f : Scalar} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (coordinate i f) := by
  have he : coordinate i f = fun x => (fderiv ℝ f x) (Pi.single i 1) :=
    funext fun x => (partial_formula (hf.differentiable (by decide)) i x).deriv
  rw [he]
  exact (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma partial_linear {f g : Scalar} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (r s : ℝ) :
    coordinate i (fun x => r * f x + s * g x) =
      fun x => r * coordinate i f x + s * coordinate i g x := by
  funext x
  exact (((partial_exists hf i x).const_mul r).fun_add
    ((partial_exists hg i x).const_mul s)).deriv

theorem grad_linear {f g : Scalar} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (r s : ℝ) (x : Point) :
    gradient (fun y => r * f y + s * g y) x =
      r • gradient f x + s • gradient g x :=
  funext fun i => congrFun (partial_linear hf hg i r s) x

theorem lap_linear {f g : Scalar} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (r s : ℝ) (x : Point) :
    laplacian (fun y => r * f y + s * g y) x =
      r * laplacian f x + s * laplacian g x := by
  have first := partial_linear (hf.differentiable (by decide)) (hg.differentiable (by decide))
  have second := fun i => partial_linear ((partial_smooth hf i).differentiable (by decide))
    ((partial_smooth hg i).differentiable (by decide)) i r s
  simp only [laplacian, Pi.add_apply, first, second]
  ring

/-- Three ordinary coordinate partials. -/
structure Partials (f fx fy fz : Scalar) : Prop where
  dx : coordinate 0 f = fx
  dy : coordinate 1 f = fy
  dz : coordinate 2 f = fz

lemma Partials.grad {f fx fy fz : Scalar} (h : Partials f fx fy fz) (x : Point) :
    gradient f x = ![fx x, fy x, fz x] := by
  funext i
  fin_cases i <;> simp [gradient, h.dx,h.dy,h.dz]

lemma Partials.lap {f fx fy fz : Scalar} (h : Partials f fx fy fz) (x : Point) :
    laplacian f x = coordinate 0 fx x + coordinate 1 fy x + coordinate 2 fz x := by
  simp only [laplacian,Pi.add_apply,h.dx,h.dy,h.dz]

lemma coordinate_of_deriv {f : Scalar} {i : Fin 3} {x : Point} {d : ℝ}
    (h : HasDerivAt (fun t => f (Function.update x i t)) d (x i)) : coordinate i f x = d :=
  h.deriv

/-- Give the diagonal second derivatives explicitly to keep the three calculations small. -/
lemma Partials.trace {f fx fy fz : Scalar} (h : Partials f fx fy fz) {x : Point}
    {r s t : ℝ} (hx : coordinate 0 fx x = r)
    (hy : coordinate 1 fy x = s) (hz : coordinate 2 fz x = t) :
    laplacian f x = r + s + t := by rw [h.lap, hx,hy,hz]

end Heat.Flows
