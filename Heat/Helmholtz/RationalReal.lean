module

public import Heat.Helmholtz.RationalTilt

@[expose] public section

/-! The two-root real test resolves every nonsingular, non-resonant chart, with a separate formula on the vanishing shear stratum. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {X : Collection p} {x : Ω} {v : ThirdIndex → ℝ} {y z : ℝ}
  {L M : Fin 3 → Batch p} {R S : Cube}

open Singular (seed bil)
variable {A B : ∀ x, Umbilic.Vec (p x)}

def Distinct (X : Collection p) := ∀ x,
  Roots.coeff (X.model x).U 0 0 ≠ Singular.pivot (X.model x) ^ 2

lemma Visible.resolved (h : Visible s 3 X) (hv : Probe (readAt p) s (Rational.third X) x v)
    (hn : Distinct X)
    (hf : FlatFamily X ∨ ∀ t, Line.evaluate (p t) (Roots.tilt (X.model t)) ≠ 0) :
    Roots.Resolved (X.model x) (view v false) (view v true) := by
  intro ζ hz hb
  have hs := X.system x
  have hk := hz.tilt hs (hn x) hb
  have hr : FlatFamily X := hf.resolve_right (fun he => he x (by
    apply Complex.ofReal_injective
    rw [hz.tilt_eq,hk,zero_mul,Complex.ofReal_zero]))
  have hh := h.kernel hv
  apply Roots.mixed_zero (Roots.harmonic hh.first hh.last ζ) (hz.radical hh)
    (Roots.regular hs) (hz.radius_ne hs)
  rw [Roots.vec_cross,Roots.poly_part]
  funext i
  exact Roots.recover_mixed hz (hz.distinct (hn x)) hk (Roots.rate_ne hs) (h.tilt hv hr i)

theorem real_sound (h : Visible s 3 X) (hn : Distinct X)
    (hf : FlatFamily X ∨ ∀ t, Line.evaluate (p t) (Roots.tilt (X.model t)) ≠ 0)
    (hr : ∀ x, ¬ Roots.Resonance (X.model x)) : Sound s X :=
  fun x _ hv => Roots.detect (X.system x) (h.kernel hv) (h.resolved hv hn hf) (hr x) (hn x)

end Heat.Helmholtz.Rational
