module

public import Heat.Helmholtz.ChainTriple

@[expose] public section

/-! A chain of centres can be fixed before the input modes are chosen. The same route works for all three modes. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

inductive Route (U : Set Point) (o : Point) : Point → Type
  | start : Route U o o
  | step {x y : Point} (prev : Route U o x) (r : ℝ)
      (inside : ball x r ⊆ U) (next : y ∈ ball x r) : Route U o y

theorem route (hu : IsOpen U) (hc : IsPreconnected U) (ho : o ∈ U) :
    ∀ p ∈ U, Nonempty (Route U o p) := by
  refine connected_propagation hu hc ho ⟨.start⟩ ?_
  rintro x r ⟨D⟩ hi y hy
  exact ⟨.step D r hi hy⟩

def Route.Check (P : Jets) : {x : Point} → Route U o x → Jets → Prop
  | _,.start,S => S = P
  | _,.step (x:=x) (y:=y) D r _ _,S =>
    ∃ Q, Route.Check P D Q ∧ Growth Q r ∧ HasFPowerSeriesAt (extension x Q) S y

variable {D : Route U o x}

lemma Route.chain (h : D.Check P S) : Chain U o P x S := by
  induction D generalizing S with
  | start =>
    change S = P at h
    rw [h]
    exact .start
  | step D r hi hy ih =>
    obtain ⟨Q,hq,hg,hs⟩ := h
    exact .move (ih hq) hi hy hg hs

lemma Route.follow (D : Route U o x) (hu : IsOpen U) (hf : EigenOn U f μ)
    (hp : HasFPowerSeriesAt f P o) :
    ∃ S, D.Check P S ∧ HasFPowerSeriesAt f S x := by
  induction D with
  | start => exact ⟨P,rfl,hp⟩
  | step D r hi hy ih =>
    obtain ⟨Q,hq,hf'⟩ := ih
    have he := unique_formula hy.1 hf' (restrict hf hi) (EventuallyEq.refl _ _)
    obtain ⟨S,hs⟩ := Reg.eigen_analytic hu hf _ (hi hy)
    exact ⟨S,⟨Q,hq,necessary (restrict hf hi) hf',
      hs.congr (he.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hy))⟩,hs⟩

end Heat.Helmholtz.Taylor
