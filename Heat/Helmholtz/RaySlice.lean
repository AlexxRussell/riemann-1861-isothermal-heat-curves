module

public import Heat.Helmholtz.BasisTheorem

@[expose] public section

/-! Analytic restriction to an axial line through the marked point, parametrized with origin zero. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Heat.Helmholtz.Rational.Cauchy (First Law Along Admissible axial)
open Realize (Invariant gen Transfer Send)
variable {l : Fin 3} {K : Type} {a : K → Batch p} {c : Bool → Batch p}

open Null (atPoint)
open ODEBasis (Derivative derivatives)
variable {o : Point}


def lineAt (o : Point) (l : Fin 3) (z : Point) := o + z l • axis l

@[simp] lemma line_zero (o : Point) (l : Fin 3) : lineAt o l 0 = o := by simp [lineAt]

lemma line_analytic (o : Point) (l : Fin 3) (z : Point) :
    AnalyticAt ℝ (lineAt o l) z :=
  analyticAt_const.add ((anaCoord (A:=fun x => x) analyticAt_id l).smul analyticAt_const)

lemma line_tendsto (o : Point) (l : Fin 3) : Tendsto (lineAt o l) (𝓝 0) (𝓝 o) := by
  simpa using (line_analytic o l 0).continuousAt.tendsto

lemma line_slope (o : Point) (l i : Fin 3) (z : Point) :
    D (axis i) (lineAt o l) z = (axis i l) • axis l := by
  have hc := anaCoord (A:=fun x => x) (x:=z) analyticAt_id l
  have hh : AnalyticAt ℝ (fun y : Point => y l • axis l) z := hc.smul analyticAt_const
  rw [show lineAt o l = (fun y : Point => o + y l • axis l) from rfl,
    D_add _ analyticAt_const hh,
    D_smul _ hc analyticAt_const,D_const,D_const,D_coord (A:=fun x => x) _ analyticAt_id,D_id]
  simp

def restriction (o : Point) (l : Fin 3) : germs o →+* germs 0 where
  toFun f := ⟨f.val.compTendsto (lineAt o l) (line_tendsto o l),by
    obtain ⟨F,hF,rfl⟩ := Null.rep f
    have h : AnalyticAt ℝ F (lineAt o l 0) := by rwa [line_zero]
    exact ⟨F ∘ lineAt o l,h.comp (line_analytic o l 0),rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := by
    obtain ⟨F,hF,rfl⟩ := Null.rep f
    obtain ⟨G,hG,rfl⟩ := Null.rep g
    rfl
  map_mul' f g := by
    obtain ⟨F,hF,rfl⟩ := Null.rep f
    obtain ⟨G,hG,rfl⟩ := Null.rep g
    rfl

lemma restrict_value (l : Fin 3) (f : germs o) :
    evaluate _ (restriction o l f) = evaluate o f := by
  obtain ⟨F,hF,rfl⟩ := Null.rep f
  change F (lineAt o l 0) = F o
  rw [line_zero]

end Ray

end Heat.Helmholtz.Rational
