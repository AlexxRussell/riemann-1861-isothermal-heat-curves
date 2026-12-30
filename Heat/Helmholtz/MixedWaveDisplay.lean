module

public import Heat.Helmholtz.MixedWaveTable

@[expose] public section

/-! A representative for every coordinate of the mixed third-order state. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open Null (germs)
open Line (evaluate)
open Fiber (Submersion)
open Recovery (table table_tracks table_at)
open Fibre (Shows)
open BiWave (Stack traceD trace_shows mix)
open ConstantMode (Pair)
open Fiber.Envelope (shear shear_ana)
variable {o : Point} {μ ν σ c t : ℝ}
  {A B Z R Y : Scalar} {B₀ : Set Point} {F : Labels → ℝ}

def display (A B : Scalar) (μ ν σ c t : ℝ) (F : Labels → ℝ) : Slot → Scalar :=
  let R := shear A B t
  Sum.elim (fun i _ => ![μ,ν,σ,c,t] i)
    (Sum.elim (fun j : Stack 3 => traceD _ R j.2)
      (Sum.elim (fun j : Stack 2 => traceD _ B j.2)
        (fun w => derivative F w.2.val (w.1.val-w.2.val) ∘ Flows.pair R B)))

def create (ha : AnalyticAt ℝ A o) (hb : AnalyticAt ℝ B o)
    (h : Pair μ ν σ c (Null.atPoint ha) (Null.atPoint hb)) (hd : SpeedChart (shear A B t) B F o) :
    Seed :=
  ⟨o,![μ,ν,σ,c],t,Null.atPoint ha,Null.atPoint hb,table hd.sub hd.ana,h,hd.speed,
    table_tracks hd.sub hd.ana,hd.independent⟩

lemma fit (ha : AnalyticAt ℝ A o) (hb : AnalyticAt ℝ B o)
    (h : Pair μ ν σ c (Null.atPoint ha) (Null.atPoint hb)) (hd : SpeedChart (shear A B t) B F o) :
    Parametric.Fits (state data) (display A B μ ν σ c t F) (create ha hb h hd) := by
  rintro (j|w|w|w)
  · exact Shows.constant _
  · exact trace_shows (x:=create ha hb h hd) (f:=data.R) (A:=shear A B t)
      ⟨shear_ana ha hb t,rfl⟩ w.2
  · exact trace_shows (x:=create ha hb h hd) (f:=data.B) (A:=B) ⟨hb,rfl⟩ w.2
  exact shows_row hd.sub hd.ana w.2.val (w.1.val-w.2.val)

end MixedWave

end Heat.Helmholtz.Rational
