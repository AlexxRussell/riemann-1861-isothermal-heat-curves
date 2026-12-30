module

public import Heat.Flows.RootDrift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}

variable {p q ℓ m : ℝ} {α β : ℝ → ℝ}


abbrev Correction := ℝ → ℝ → ℝ → ℝ → ℝ

structure Particular (s d k ℓ m : ℝ) (P : Correction) : Prop where
  regular : ∀ p q J I, Good J I (P p q)
  evolution : ∀ p q t x, errorTerm radius 4 (P p q) t x =
    forcing d k m (linear s d ℓ p q t) q x

/-- The degree-two Taylor correction coming from applying the reduced
operator twice to p h + q h² at the base time s. -/
def quadratic (s d k ℓ m : ℝ) : Correction := fun p q t x =>
  (t-s)*forcing d k m p q x + (t-s)^2/2*(d*speed d ℓ q+8*k*q)

lemma quadratic_lift (s d k ℓ m : ℝ) :
    Particular s d k ℓ m (quadratic s d k ℓ m) := by
  constructor
  · intro p q J I
    constructor
    · intro t _ x _
      apply ContDiffAt.analyticAt
      unfold quadratic forcing
      fun_prop
    intro t _ x _
    change ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => quadratic s d k ℓ m p q y.1 y.2) (t,x)
    unfold quadratic forcing
    fun_prop
  intro p q t x
  have ht : HasDerivAt (fun t => quadratic s d k ℓ m p q t x)
      (forcing d k m p q x+(t-s)*(d*speed d ℓ q+8*k*q)) t := by
    unfold quadratic
    apply HasDerivAt.congr_deriv
    · repeat' first
      | exact hasDerivAt_const _ _
      | exact hasDerivAt_id' _
      | apply HasDerivAt.fun_add
      | apply HasDerivAt.fun_pow
      | apply HasDerivAt.fun_mul
    ring
  have hx (y) : HasDerivAt (quadratic s d k ℓ m p q t) ((t-s)*2*q*k) y := by
    unfold quadratic forcing
    compute_derivative
  have he : deriv (quadratic s d k ℓ m p q t) = fun _ => (t-s)*2*q*k :=
    funext fun y => (hx y).deriv
  unfold errorTerm L time
  rw [ht.deriv,he,(hasDerivAt_const x ((t-s)*2*q*k)).deriv]
  unfold linear forcing
  ring

/-- For the opposite shifts the correction can be entirely spatial.
The second extra generator is harmonic. -/
def harmonic (m : ℝ) : Correction := fun _ q _ x => -q*(x^2/2+m*x/2)

lemma harmonic_lift (s m : ℝ) : Particular s 0 4 0 m (harmonic m) := by
  constructor
  · intro p q J I
    apply Good.static
    intro x _
    apply ContDiffAt.analyticAt
    fun_prop
  intro p q t x
  have hx (y) : HasDerivAt (harmonic m p q t) (-q*(y+m/2)) y := by
    unfold harmonic
    apply HasDerivAt.congr_deriv
    · repeat' first
      | exact hasDerivAt_const _ _
      | exact hasDerivAt_id' _
      | apply HasDerivAt.fun_add
      | apply HasDerivAt.fun_pow
      | apply HasDerivAt.fun_mul
    ring
  have he : deriv (harmonic m p q t) = fun y => -q*(y+m/2) :=
    funext fun y => (hx y).deriv
  have hd : HasDerivAt (fun y => -q*(y+m/2)) (-q) x := by compute_derivative
  have ht : time (harmonic m p q) t x = 0 := (hasDerivAt_const t (-q*(x^2/2+m*x/2))).deriv
  rw [errorTerm,ht,L,he,hd.deriv]
  unfold radius forcing
  ring

end Root
end Split
end Heat.Flows
