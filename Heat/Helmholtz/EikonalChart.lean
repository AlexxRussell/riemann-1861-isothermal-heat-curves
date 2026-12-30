module

public import Heat.Helmholtz.EikonalLift

@[expose] public section

/-! A local coordinate chart for a regular unit potential. Harmonicity on the label plane is equivalent to the pulled-back equation. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

open Flows.Hol (coords harmonicAt gradC)
open Bivariate (step)

variable {q : Labels} {j : ℂ → ℂ} {w₀ : ℂ} {R : Labels → ℝ} {σ : ℝ}

open Recovery (pull pull_at table table_at table_tracks binary)

variable {x y : Scalar} {d : ℂ → ℂ}

structure Chart (u : Q p) (x y : Scalar) : Prop where
  sub : Fiber.Submersion x y p
  left : Null.atPoint sub.aa = u.re
  right : Null.atPoint sub.ab = u.im

lemma chart_of_independent (h : IsUnit (transverse u ⬝ᵥ transverse u)) : ∃ x y, Chart u x y := by
  obtain ⟨x,hx,he⟩ := Null.rep u.re
  obtain ⟨y,hy,hf⟩ := Null.rep u.im
  have hu := (h.map (evaluate p)).ne_zero
  rw [transverse,direction,← he,← hf,Line.grad_at,Line.grad_at,
    Line.cross_pack,Line.dot_pack,Line.evaluate_at] at hu
  refine ⟨x,y,⟨hx,hy,fun hz => hu ?_⟩,he,hf⟩
  change (gradient x p ⨯₃ gradient y p) ⬝ᵥ (gradient x p ⨯₃ gradient y p) = 0
  rw [hz,zero_dotProduct]

lemma Regular.chart (h : Regular u) : ∃ x y, Chart u x y := chart_of_independent h.independent

lemma Chart.value (h : Chart u x y) : coords (pair x y p) = ev p u := by
  apply Complex.ext
  · rw [Flows.Hol.coord_re,ev_re,← h.left,Line.evaluate_at]
    rfl
  · rw [Flows.Hol.coord_im,ev_im,← h.right,Line.evaluate_at]
    rfl

lemma Chart.tracks (h : Chart u x y) (ha : AnalyticAt ℝ R (pair x y p)) :
    Recovery.Tracks u.re u.im (table h.sub ha) := by
  rw [← h.left,← h.right]
  exact table_tracks h.sub ha

lemma Chart.descend (h : Chart u x y) (he : walk (transverse u) a = 0) :
    ∃ R : Labels → ℝ, ∃ ha : AnalyticAt ℝ R (pair x y p), table h.sub ha 0 0 = a := by
  obtain ⟨A,hA,rfl⟩ := Null.rep a
  rw [transverse,direction,← h.left,← h.right,Line.grad_at,Line.grad_at,
    Line.cross_pack,Umbilic.walk_pack,Null.zero_iff] at he
  obtain ⟨F,hF,hg⟩ := h.sub.factor ⟨hA,he⟩
  refine ⟨F,hF,?_⟩
  rw [table_at,Null.eq_iff]
  exact hg.symm

lemma Chart.harmonic (h : Chart u x y) (ha : AnalyticAt ℝ R (pair x y p)) :
    table h.sub ha 2 0 + table h.sub ha 0 2 = 0 ↔
      ∀ᶠ z in 𝓝 (pair x y p), harmonicAt R z := by
  have hxx := Bivariate.step_analytic (Bivariate.step_analytic ha e₁) e₁
  have hyy := Bivariate.step_analytic (Bivariate.step_analytic ha e₂) e₂
  change pull h.sub (Bivariate.X (Bivariate.X (Bivariate.atPoint ha))) +
    pull h.sub (Bivariate.Y (Bivariate.Y (Bivariate.atPoint ha))) = 0 ↔ _
  simp only [Bivariate.X,Bivariate.Y,Bivariate.value,pull_at]
  change Null.atPoint ((hxx.comp h.sub.pair_ana).add (hyy.comp h.sub.pair_ana)) = 0 ↔ _
  rw [Null.zero_iff]
  exact ⟨fun he => h.sub.recover he,fun he => h.sub.pair_cont.eventually he⟩

end Heat.Helmholtz.Elliptic
