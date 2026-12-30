module

public import Heat.Helmholtz.FibreSlopes

@[expose] public section

/-! Every chosen puncture is represented by real analytic functions which remain simple roots on a neighbourhood. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

open Null (atPoint diff)
variable {A B C : Scalar} {U V W : germs o}

open ScalarJet (GA Uses derivativeFamily)
open Heat.Helmholtz.Invertible (Tracks run bend Bin simple)
open Conic (RingC)
variable {H : Fin 3 → germs o} {S : Invertible.Sheet H} {ζ : GA o}
  {g : Point → ℂ} {i : Fin 3}

lemma uses_near (h : Uses ζ g) (hw : ScalarJet.read o ζ ≠ 0) :
    ∀ᶠ y in 𝓝 o, g y ≠ 0 := by
  obtain ⟨A,hA,ha⟩ := Null.rep ζ.re
  obtain ⟨B,hB,hb⟩ := Null.rep ζ.im
  have hr : A =ᶠ[𝓝 o] fun y => (g y).re :=
    Germ.coe_eq.mp ((congrArg Subtype.val ha).trans h.1)
  have hi : B =ᶠ[𝓝 o] fun y => (g y).im :=
    Germ.coe_eq.mp ((congrArg Subtype.val hb).trans h.2)
  have he : ScalarJet.read o ζ = ⟨A o,B o⟩ := by
    apply Complex.ext
    · rw [ScalarJet.read_re,←ha];rfl
    rw [ScalarJet.read_im,←hb];rfl
  have hn : A o ≠ 0 ∨ B o ≠ 0 := by
    by_contra! hn
    apply hw
    rw [he,hn.1,hn.2]
    rfl
  rcases hn with hn|hn
  · filter_upwards [hr,hA.continuousAt.eventually_ne hn] with y hy hx
    exact fun h => hx (by rw [hy,h];rfl)
  filter_upwards [hi,hB.continuousAt.eventually_ne hn] with y hy hx
  exact fun h => hx (by rw [hy,h];rfl)

lemma uses_zero (h : Uses ζ g) (he : ζ = 0) : ∀ᶠ y in 𝓝 o, g y = 0 := by
  subst ζ
  have hr : (fun _ => (0:ℝ)) =ᶠ[𝓝 o] fun y => (g y).re := Germ.coe_eq.mp h.1
  have hi : (fun _ => (0:ℝ)) =ᶠ[𝓝 o] fun y => (g y).im := Germ.coe_eq.mp h.2
  filter_upwards [hr,hi] with y h k
  exact Complex.ext h.symm k.symm

def chosen (A B : Scalar) : Fin 3 → Point → RingC :=
  ![run A B 0,derivativeFamily (run A B 0),derivativeFamily (derivativeFamily (run A B 0))]

lemma track_chosen (h : Shows A U) (k : Shows B V) (i : Fin 3) :
    Tracks o (chosen A B i) (Ray.factor i (bend U V)) := by
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨hb,rfl⟩ := k
  have h₀ := Invertible.track_run ha hb 0 (by decide)
  fin_cases i
  · exact h₀
  · exact h₀.deriv
  exact h₀.deriv.deriv

lemma branches (h : Shows A S.m) (k : Shows B S.l) (hz : Ray.Named S i ζ) :
    ∃ g : Point → ℂ, Shows (fun y => (g y).re) ζ.re ∧ Shows (fun y => (g y).im) ζ.im ∧
      ∀ᶠ y in 𝓝 o, g y ∈ simple (chosen A B i) y := by
  obtain ⟨X,hX,hx⟩ := Null.rep ζ.re
  obtain ⟨Y,hY,hy⟩ := Null.rep ζ.im
  let g : Point → ℂ := fun y => ⟨X y,Y y⟩
  have hu : Uses ζ g := ⟨(congrArg Subtype.val hx).symm,(congrArg Subtype.val hy).symm⟩
  have ht := track_chosen h k i
  refine ⟨g,⟨hX,hx⟩,⟨hY,hy⟩,?_⟩
  exact (uses_zero (ht.represents hu) hz.2.1).and (uses_near (ht.deriv.represents hu) hz.2.2)

end Fibre

end Heat.Helmholtz.Rational
