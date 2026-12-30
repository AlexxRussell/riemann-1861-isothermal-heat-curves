module

public import Heat.Helmholtz.MixedWaveCharts
public import Heat.Helmholtz.BiWaveGlobal
public import Heat.Helmholtz.EllipticTable

@[expose] public section

/-! Represent a two-label speed profile and all its derivatives on the same open neighbourhood. -/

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

def derivative (F : Labels → ℝ) (i j : ℕ) : Labels → ℝ :=
  (Elliptic.represented F i j).choose

lemma shows_row (hs : Submersion R B o) (hf : AnalyticAt ℝ F (Flows.pair R B o)) (i j : ℕ) :
    Shows (derivative F i j ∘ Flows.pair R B) (table hs hf i j) := by
  obtain ⟨k,hk⟩ := (Elliptic.represented F i j).choose_spec _ hf
  refine ⟨k.comp hs.pair_ana,?_⟩
  rw [table,hk,Recovery.pull_at]
  rfl

structure SpeedChart (R B : Scalar) (F : Labels → ℝ) (o : Point) : Prop where
  sub : Submersion R B o
  ana : AnalyticAt ℝ F (Flows.pair R B o)
  local_eq : speedSq R =ᶠ[𝓝 o] F ∘ Flows.pair R B
  active : regular R (speedSq R) o

lemma SpeedChart.speed (h : SpeedChart R B F o) :
    Umbilic.speed (Null.atPoint h.sub.aa) = table h.sub h.ana 0 0 := by
  rw [Umbilic.speed,Line.grad_at,Line.dot_pack,table_at,Null.eq_iff]
  exact h.local_eq

lemma SpeedChart.independent (h : SpeedChart R B F o) :
    evaluate o (table h.sub h.ana 0 1) ≠ 0 := by
  intro hz
  have he : Null.atPoint (show AnalyticAt ℝ (speedSq R) o from
      anaDot (anaGrad h.sub.aa) (anaGrad h.sub.aa)) = table h.sub h.ana 0 0 := by
    rw [table_at,Null.eq_iff]
    exact h.local_eq
  have hg : gradient (speedSq R) o = evaluate o (table h.sub h.ana 1 0) • gradient R o := by
    funext i
    have ht := table_tracks h.sub h.ana 0 0 i
    change Line.grad (table h.sub h.ana 0 0) i =
      table h.sub h.ana 1 0 * Line.grad (Null.atPoint h.sub.aa) i +
      table h.sub h.ana 0 1 * Line.grad (Null.atPoint h.sub.ab) i at ht
    rw [←he,Line.grad_at,Line.grad_at] at ht
    have ht' := congrArg (evaluate o) ht
    rw [map_add,map_mul,map_mul,hz,zero_mul,add_zero] at ht'
    exact ht'
  exact h.active (by rw [hg,map_smul,cross_self,smul_zero])

end MixedWave

end Heat.Helmholtz.Rational
