module

public import Heat.Helmholtz.RealizeTest
public import Heat.Helmholtz.SingularConverse

@[expose] public section

/-! The affine Gram relation of an ordinary recovered chart forces rank exactly two. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

variable {X : ℕ → ℕ → Batch p} {Y : Recovery.Rows o}

variable {σ : ℝ} {P : Recovery.Patch M A B C σ o}

open Umbilic (walk transport)
open Singular (gramVec alongGram secondGram)
variable {μ ν : ℝ} {W : Recovery.Model o}

def slopeVec (W : Recovery.Model o) := ![W.U 0 0,W.V 0 0,1]

lemma along (h : Recovery.System M W) :
    alongGram W.a W.b = Umbilic.walk W.field W.t • slopeVec W := by
  funext i
  fin_cases i
  · change Umbilic.walk W.field (Line.grad W.a ⬝ᵥ Line.grad W.a) =
      Umbilic.walk W.field W.t * W.U 0 0
    rw [h.frame.first,Umbilic.walk_add,Singular.kill_row h.trackC,Umbilic.walk_mul,
      Singular.kill_row h.trackU,zero_add,mul_zero,add_zero]
  · change Umbilic.walk W.field (Line.grad W.a ⬝ᵥ Line.grad W.b) =
      Umbilic.walk W.field W.t * W.V 0 0
    rw [h.frame.mixed,Umbilic.walk_add,Singular.kill_row h.trackD,Umbilic.walk_mul,
      Singular.kill_row h.trackV,zero_add,mul_zero,add_zero]
  exact (mul_one _).symm

lemma along_second (h : Recovery.System M W) :
    secondGram W.a W.b = Umbilic.walk W.field (Umbilic.walk W.field W.t) • slopeVec W := by
  rw [secondGram,along h]
  change Umbilic.transport W.field _ = _
  have hz : Umbilic.transport W.field (slopeVec W) = 0 := by
    funext i
    fin_cases i
    · exact Singular.kill_row h.trackU 0 0
    · exact Singular.kill_row h.trackV 0 0
    exact Singular.walk_one _
  rw [Umbilic.transport_smul,hz,smul_zero,add_zero]

structure Seed (A B : Scalar) (o : Point) : Prop extends Submersion A B o where
  varying : Helmholtz.first A B o ≠ 0
  line : ∀ᶠ x in 𝓝 o, wedge A B x = 0

lemma seed (P : Recovery.Patch M A B C σ o) : Seed A B o := by
  let h := P.ordinary.submersion
  have hw : alongGram (Null.atPoint h.aa) (Null.atPoint h.ab) ⨯₃
      secondGram (Null.atPoint h.aa) (Null.atPoint h.ab) = 0 := by
    change alongGram P.model.a P.model.b ⨯₃ secondGram P.model.a P.model.b = 0
    simp only [along P.system,along_second P.system,map_smul,LinearMap.smul_apply,
      cross_self,smul_zero]
  rw [Singular.along_at,Singular.second_at,Line.cross_pack] at hw
  refine ⟨h,?_,?_⟩
  · intro e
    apply P.ordinary.rate
    exact (Z_coord A B h.aG 2).trans (congrFun e 2)
  have hh (j : Fin 3) := (Null.zero_iff (anaCoord (anaWedge h.aa h.ab) j)).mp (congrFun hw j)
  exact (eventually_all.mpr hh).mono fun _ hy => funext hy

end Realize

end Heat.Helmholtz.Rational
