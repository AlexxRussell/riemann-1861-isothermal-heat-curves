module

public import Heat.Helmholtz.MixedWaveSensor

@[expose] public section

/-! Eight real readings of the leading arrays as an explicit linear map. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

open BiWave (Stack stack slot stack_jet stack_lower normal peak)
open Parametric (Extended augmented SpacePlus sensor AvailablePlus)
open Module (finrank)
variable {Ω : Type} {p : Ω → Point} {x : Ω}

variable {D : Bundle p} {v : Extended Slot (Fin 5) → ℝ}

abbrev Reading := (Ports → ℝ) →ₗ[ℝ] ℝ

def sample (Y : Point) (a : Axis → Reading) : Reading := ∑ i, Y i • a i

lemma sample_apply (Y : Point) (a : Axis → Reading) (v : Ports → ℝ) :
    sample Y a v = Y ⬝ᵥ fun i => a i v := by
  simp only [sample,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,dotProduct]

def binary (Y : Point) (a : Fin 4) :=
  sample Y fun i => LinearMap.proj (.inl (i,value ⟨3,a⟩))

def entries (Y : Point) (i j : Axis) :=
  sample Y fun k => sample Y fun l => LinearMap.proj (.inl (i,idx j k l))

lemma binary_apply (Y : Point) (a) (v : Ports → ℝ) :
    binary Y a v = freeRead Y v a := by
  simp only [binary,sample_apply,LinearMap.proj_apply,freeRead]

lemma entries_apply (Y : Point) (i j) (v : Ports → ℝ) :
    entries Y i j v = compress Y (tensor v) i j := by
  simp only [entries,sample_apply,LinearMap.proj_apply,compress]
  rfl

def samples (S : Axis → Point) (t : ℝ) :
    (Ports → ℝ) →ₗ[ℝ] ((Fin 4 → ℝ) × Point × ℝ) :=
  let Y := direction t
  LinearMap.prod (LinearMap.pi (binary Y))
    (LinearMap.prod (LinearMap.pi (fun i => sample Y (entries Y i)))
      (MixedWave.D S t • entries Y 1 2 - J S t • entries Y 1 1))

lemma reads (h : samples S t v = 0) :
    (∀ a, freeRead (direction t) v a = 0) ∧
    Plane (compress (direction t) (tensor v)) t ∧
    MixedWave.D S t * compress (direction t) (tensor v) 1 2 -
      J S t * compress (direction t) (tensor v) 1 1 = 0 := by
  refine ⟨fun a => ?_,fun i => ?_,?_⟩
  · simpa [samples,binary_apply] using congrFun (congrArg Prod.fst h) a
  · simpa [samples,sample_apply,entries_apply] using
      congrFun (congrArg Prod.fst (congrArg Prod.snd h)) i
  simpa [samples,entries_apply] using congrArg Prod.snd (congrArg Prod.snd h)

end MixedWave

end Heat.Helmholtz.Rational
