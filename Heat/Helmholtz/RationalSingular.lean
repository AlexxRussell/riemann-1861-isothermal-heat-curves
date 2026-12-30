module

public import Heat.Helmholtz.RationalPrimary

@[expose] public section

/-! Uniform reconstruction on the singular finite stratum with persistent primary roundness. -/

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

def RoundFamily (X : Collection p) := ∀ x, Singular.IsRound (X.model x)
    (Singular.principal (X.model x))

lemma Visible.round (h : Visible s 3 X) (hv : Probe (readAt p) s (Rational.third X) x v)
    (hr : RoundFamily X) (i : Fin 3) :
    Singular.round (seed (Singular.normal (X.model x))) (seed (Line.grad (X.model x).b))
      ((view v false-Singular.pivot (X.model x) • view v true) i) := by
  have ht := h.principal_symbol x v h.tangent h.tangent i
  have hu := h.principal_symbol x v h.field h.field i
  have hl := h.principal_symbol x v h.tangent h.field i
  have hm := h.principal_symbol x v h.field h.tangent i
  have hh := (ht.sub (hu.left (h.axis.dot h.axis))).kill hv
    (funext fun t => (hr t).1)
  have hk := (hl.add hm).kill hv (funext fun t => (hr t).2)
  change _ - Line.evaluate (p x) (Singular.normal (X.model x) ⬝ᵥ Singular.normal (X.model x))*_ =
    0 at hh
  rw [Singular.seed_tangent,Singular.seed_field,Singular.seed_dot] at hh
  rw [Singular.seed_tangent,Singular.seed_field] at hk
  exact ⟨hh,hk⟩

theorem singular_sound (h : Visible s 3 X) (hr : RoundFamily X)
    (hs : ∀ x, Singular.singular (X.model x)) (he : ∀ x, ¬ Singular.exceptional (X.model x)) :
    Sound s X := by
  intro x v hv
  have hk := h.kernel hv
  have hn := Singular.regular (X.system x)
  have hh := Singular.tangential (Singular.harm_sub hk.first hk.last (Singular.pivot (X.model x)))
    (Singular.first_rad (hs x) hk) hn (h.round hv hr)
  have hb := Singular.anisotropic hk.last (Singular.last_rad hk hh) hn (he x)
    (Singular.last_trace hk hh)
  rw [hb,smul_zero,sub_zero] at hh
  exact ⟨hh,hb⟩

end Heat.Helmholtz.Rational
