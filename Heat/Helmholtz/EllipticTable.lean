module

public import Heat.Helmholtz.EllipticBundle

@[expose] public section

/-! Each row of a normalized analytic chart is a coherent section. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

open Recovery (binary chart table)

lemma represented (f : Labels → ℝ) (i j : ℕ) :
    ∃ g : Labels → ℝ, ∀ x, ∀ h : AnalyticAt ℝ f x, ∃ k : AnalyticAt ℝ g x,
      binary (Bivariate.atPoint h) i j = Bivariate.atPoint k := by
  induction i with
  | zero =>
    induction j with
    | zero => exact ⟨f,fun _ h => ⟨h,rfl⟩⟩
    | succ j ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨Bivariate.step e₂ g,fun x h => ?_⟩
      obtain ⟨k,hk⟩ := hg x h
      exact ⟨Bivariate.step_analytic k _,by rw [← Recovery.binary_Y,hk]; rfl⟩
  | succ i ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨Bivariate.step e₁ g,fun x h => ?_⟩
    obtain ⟨k,hk⟩ := hg x h
    exact ⟨Bivariate.step_analytic k _,by rw [← Recovery.binary_X,hk]; rfl⟩

lemma table_local {a b : Scalar} {f : Labels → ℝ} (hs : ∀ p, P p → Fiber.Submersion a b p)
    (hf : ∀ p, P p → AnalyticAt ℝ f (pair a b p)) (i j : ℕ) :
    Local (P:=P) fun p h => row (table (hs p h) (hf p h)) i j := by
  apply Local.ofReal
  intro x _
  obtain ⟨g,hg⟩ := represented f i j
  refine ⟨g ∘ pair a b,Eventually.of_forall fun y h => ?_⟩
  obtain ⟨k,hk⟩ := hg _ (hf y h)
  refine ⟨k.comp (hs y h).pair_ana,?_⟩
  change table (hs y h) (hf y h) i j = Null.atPoint _
  rw [table,hk,Recovery.pull_at]

structure Full (X : ∀ p, P p → Model p) : Prop extends Singular.Smooth X where
  c : ∀ i j, Local (P:=P) fun p h => row (X p h).C i j
  d : ∀ i j, Local (P:=P) fun p h => row (X p h).D i j
  u : ∀ i j, Local (P:=P) fun p h => row (X p h).U i j
  v : ∀ i j, Local (P:=P) fun p h => row (X p h).V i j

lemma full (a b : Scalar) (C E : Labels → Point) :
    Full (P:=Singular.Locus a b C E) (fun _ h => chart h) := by
  let P := Singular.Locus a b C E
  have hs : ∀ p, P p → Fiber.Submersion a b p := fun _ h => h.submersion
  exact ⟨Singular.smooth a b C E,
    table_local (f:=fun x => C x 0) hs (fun _ h => Fiber.Pencil.analytic_component h.intercept 0),
    table_local (f:=fun x => C x 1) hs (fun _ h => Fiber.Pencil.analytic_component h.intercept 1),
    table_local (f:=fun x => E x 0) hs (fun _ h => Fiber.Pencil.analytic_component h.direction 0),
    table_local (f:=fun x => E x 1) hs (fun _ h => Fiber.Pencil.analytic_component h.direction 1)⟩

end Heat.Helmholtz.Elliptic
