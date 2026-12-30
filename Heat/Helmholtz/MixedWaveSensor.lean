module

public import Heat.Helmholtz.MixedWaveRecover

@[expose] public section

/-! Every formal variation is detected on a single admissible real line. -/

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

variable {r : ℤ}

def freeRead (Y : Point) (v : Ports → ℝ) (a : Fin 4) :=
  Y ⬝ᵥ (fun i => v (.inl (i,value ⟨3,a⟩)))

lemma top_zero (h : v ∈ Space D x) (hr : Regular D x)
    (hy : (BiWave.normal D.R x ⨯₃ BiWave.normal D.B x) ⨯₃ Y ≠ 0)
    (he : ∀ a, freeRead Y v a = 0) : top v = 0 := by
  apply quartic_zero hr.independent hy (pair h hr).double
  intro a
  simpa only [freeRead,row_top h] using he a

lemma sensor_eq (he : ∀ j, sensor r Slot (Fin 5) j v = 0) (j : Slot) :
    ray r ⬝ᵥ (fun i => v (.inl (i,j))) = 0 := by
  simpa only [ray,dotProduct,Fin.sum_univ_three,Matrix.cons_val,one_mul,zero_mul,add_zero,
    sensor,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    using he j

lemma sees (hr : Regular D x) (hg : GoodLine (coefficient D x) r)
    (hy : (BiWave.normal D.R x ⨯₃ BiWave.normal D.B x) ⨯₃ ray r ≠ 0) :
    Parametric.Sees (Space D x) (sensor r Slot (Fin 5)) := by
  intro v h he
  have hu := top_zero h hr hy fun a => sensor_eq he (value ⟨3,a⟩)
  have hL := (pair h hr).law hu
  apply determined h hr hu
  apply hL.zero hg
  intro i j k
  have hv : tensor v i j k = fun l => v (.inl (l,idx i j k)) := by
    funext l
    rw [hL.symm.third,hL.symm.second i j l,hL.symm.first i l]
    rfl
  rw [hv]
  simpa only [direction,ray] using sensor_eq he (idx i j k)

end MixedWave

end Heat.Helmholtz.Rational
