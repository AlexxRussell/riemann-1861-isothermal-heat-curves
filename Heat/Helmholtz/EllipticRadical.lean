module

public import Heat.Helmholtz.EllipticCoherent

@[expose] public section

/-! The positive square root of a positive real analytic germ varies coherently with the base point. -/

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

variable {p : Point} {f g : germs p}

lemma sqrt_data {a : Scalar} (ha : AnalyticAt ℝ a p) (hp : 0 < a p) :
    ∃ hg : AnalyticAt ℝ (fun y => Real.sqrt (a y)) p,
      Null.atPoint hg ^ 2 = Null.atPoint ha ∧ 0 < evaluate p (Null.atPoint hg) := by
  have hg : AnalyticAt ℝ (fun y => Real.sqrt (a y)) p :=
    (ha.contDiffAt.sqrt hp.ne').analyticAt
  refine ⟨hg,?_,?_⟩
  · rw [sq]
    change Null.atPoint (hg.mul hg) = _
    apply (Null.eq_iff _ ha).mpr
    filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact Real.mul_self_sqrt (le_of_lt hy)
  rw [Line.evaluate_at]
  exact Real.sqrt_pos.mpr hp

lemma root_exists (hf : 0 < evaluate p f) : ∃ g : germs p, g^2=f ∧ 0 < evaluate p g := by
  obtain ⟨a,ha,rfl⟩ := Null.rep f
  rw [Line.evaluate_at] at hf
  obtain ⟨hg,hq⟩ := sqrt_data ha hf
  exact ⟨Null.atPoint hg,hq⟩

def radical (hf : 0 < evaluate p f) := (root_exists hf).choose

lemma radical_sq (hf : 0 < evaluate p f) : radical hf ^ 2 = f :=
  (root_exists hf).choose_spec.1

lemma radical_pos (hf : 0 < evaluate p f) : 0 < evaluate p (radical hf) :=
  (root_exists hf).choose_spec.2

lemma radical_eq (hf : 0 < evaluate p f) (hg : g^2=f) (hp : 0 < evaluate p g) :
    radical hf = g := by
  have hu : IsUnit (radical hf+g) :=
    Recovery.unit (by rw [map_add]; exact (add_pos (radical_pos hf) hp).ne')
  apply hu.mul_left_cancel
  linear_combination radical_sq hf - hg

lemma coherent_root (ha : Coherent F) (hp : ∀ x, ∀ h : P x, 0 < evaluate x (F x h)) :
    Coherent (P:=P) fun x h => radical (hp x h) := by
  intro x hx
  obtain ⟨a,ha⟩ := ha x hx
  refine ⟨fun y => Real.sqrt (a y),?_⟩
  filter_upwards [ha] with y hy
  intro h
  obtain ⟨hf,he⟩ := hy h
  have hh := hp y h
  rw [he,Line.evaluate_at] at hh
  obtain ⟨hg,hg₁,hg₂⟩ := sqrt_data hf hh
  exact ⟨hg,radical_eq (hp y h) (hg₁.trans he.symm) hg₂⟩

end Heat.Helmholtz.Elliptic
