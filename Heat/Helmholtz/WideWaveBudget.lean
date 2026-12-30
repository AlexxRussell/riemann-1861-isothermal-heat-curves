module

public import Heat.Helmholtz.WideWaveState

@[expose] public section

/-! A nonzero cubic gives a noncharacteristic integer line and at most eighteen analytic inputs. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Ray (packet Path Tensor slice atWord)
open BiWave (Stack stack slot)
open Parametric (SpaceAt Ends slopes eye Available)
open ConstantMode (Source)
variable {Ω : Type} {q : Ω → Point} {x : Ω} {D : Source q}

lemma probes (D : Source q) (x : Ω) :
    Probes (table (D.left x) (D.right x)) (mode (state D) x lhs) (mode (state D) x rhs) := by
  refine ⟨(left_mode D).sound,(right_mode D).sound,faithful,fun z => ?_⟩
  have hl := left_mode D
  have hr := right_mode D
  have hv := volume_vanish (hl.packet z) (hr.packet z) z.property D.volume_zero
  exact solves_of_change (variation_code (first_left (hl.sound z) (hl.harmonic z))
    (first_right (hr.sound z) (hr.harmonic z)) (Singular.direction _ _) (Ray.minor _ _)
      (Line.grad _) (Line.grad _)) hv.1 hv.2

def Clear (u v : germs p) := det (table u v) ≠ 0

lemma available (h : Clear (D.left x) (D.right x)) : Available (state D) 18 x := by
  have hp := probes D x
  obtain ⟨j,hj⟩ := good_tilt (linear_bound _) (cubic_bound _ _) (matrix_det _ _ _) h
  refine ⟨⟨j,?_⟩,hp.dimension h⟩
  intro z hz he
  let w : SpaceAt (state D) x := ⟨z,hz⟩
  have hj' : IsCoprime (det (table (D.left x) (D.right x))) (tilt ((j.val : ℤ) : ℝ)) := by
    rw [Int.cast_natCast]
    exact hj
  exact congrArg Subtype.val (hp.zero (tilt_degree _) hj' w
    ((left_mode D).kills w he) ((right_mode D).kills w he))

theorem menu (D : Source q) :
    ∃ L : Parametric.Menu (state D) 18,
      Parametric.Complete (state D) L (fun x => Clear (D.left x) (D.right x)) := by
  obtain ⟨L,hL⟩ := Parametric.menu (state D) 18
  exact ⟨L,hL.weaken fun _ h => available h⟩

end WideWave

end Heat.Helmholtz.Rational
