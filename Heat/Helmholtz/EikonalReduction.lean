module

public import Heat.Helmholtz.EikonalRegular

@[expose] public section

/-! A real eigenmode over a regular potential is harmonic in its two labels and satisfies the drift equation. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

open Recovery (Tracks)
variable {F : Rows p} {σ : ℝ}

lemma track_basic (h : Tracks u.re u.im F) (i j : ℕ) :
    walk (transverse u) (F i j) = 0 := by
  rw [transverse,h.walk,Singular.direction_left,Singular.direction_right]
  ring

def remainderMode (u : Q p) (F : Rows p) :=
  F 2 0 + F 1 0 * Line.lap u.re + F 0 1 * Line.lap u.im

lemma Potential.scalar (hp : Potential u) (h : Tracks u.re u.im F) :
    Line.lap (F 0 0) = remainderMode u F + (F 2 0 + F 0 2) * Umbilic.speed u.im := by
  rw [Singular.track_lap h,hp.speed,hp.orthogonal,remainderMode]
  ring

lemma Potential.fixed (hp : Potential u) (h : Tracks u.re u.im F) :
    walk (transverse u) (remainderMode u F) = 0 := by
  simp only [remainderMode,Umbilic.walk_add,Umbilic.walk_mul,track_basic h,hp.stationary.1,
    hp.stationary.2]
  ring

theorem Regular.eigen (hr : Regular u) (h : Tracks u.re u.im F) :
    Line.Eigen σ (F 0 0) ↔
      F 2 0+F 0 2=0 ∧ remainderMode u F = Null.const p σ * F 0 0 := by
  rw [Line.Eigen,hr.potential.scalar h]
  constructor
  · intro he
    have hh := congrArg (walk (transverse u)) he
    simp only [Umbilic.walk_add,Umbilic.walk_mul,track_basic h,hr.potential.fixed h,
      Umbilic.walk_const,zero_mul,mul_zero,zero_add,add_zero] at hh
    have hq : F 2 0+F 0 2 = 0 := hr.varying.mul_right_cancel (by rw [hh,zero_mul])
    exact ⟨hq,by rwa [hq,zero_mul,add_zero] at he⟩
  rintro ⟨hq,hf⟩
  rw [hq,zero_mul,add_zero,hf]

end Heat.Helmholtz.Elliptic
