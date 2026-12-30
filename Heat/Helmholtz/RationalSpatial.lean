module

public import Heat.Helmholtz.RationalProlong

@[expose] public section

/-! Repeated prolongation recovers all spatial jets through order five before the first missing label jet. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

variable {L M W : Fin 3 → Batch p}

lemma Principal.raise (hp : Principal s (n+1) X f g) (h : Visible s (n+1) X)
    (hv : Tangent s (Rational.normal X)) (ha : Jet s (n+2) X.a) (hb : Jet s (n+2) X.b)
    (hf : Jet s (n+1) f) (hg : Jet s (n+1) g)
    (hl : Jet s n (lap f)) (hk : Jet s n (lap g)) :
    Jet s (n+2) f ∧ Jet s (n+2) g := by
  induction n generalizing f g with
  | zero => exact hp.prolong h hv hf hg hl hk
  | succ n ih =>
    have ht (i : Fin 3) : Jet s (n+2) (d i f) ∧ Jet s (n+2) (d i g) := by
      apply ih (hp.lower (h.le (le_refl _)) ha hb hf hg i) (h.le (by omega)) ha.down hb.down
        (hf.lower i) (hg.lower i)
      · rw [lap_d];exact hl.lower i
      rw [lap_d];exact hk.lower i
    exact ⟨Jet.up hf.base (fun i => (ht i).1),Jet.up hg.base (fun i => (ht i).2)⟩

theorem Visible.raise (h : Visible s (n+2) X) (hv : Tangent s (Rational.normal X))
    (ha : Jet s (n+2) X.a) (hb : Jet s (n+2) X.b) :
    Jet s (n+3) X.a ∧ Jet s (n+3) X.b := by
  have ht (i : Fin 3) : Jet s (n+2) (d i X.a) ∧ Jet s (n+2) (d i X.b) := by
    apply (h.principal ha hb i).raise (h.le (by omega)) hv ha hb (ha.lower i) (hb.lower i)
    · rw [lap_d];exact ((h.lapA ha hb).lower i).down
    rw [lap_d];exact ((h.lapB ha hb).lower i).down
  exact ⟨Jet.up ha.base (fun i => (ht i).1),Jet.up hb.base (fun i => (ht i).2)⟩

theorem Visible.fifth (h : Visible s 4 X) (hv : Tangent s (Rational.normal X))
    (ha : Jet s 3 X.a) (hb : Jet s 3 X.b) : Jet s 5 X.a ∧ Jet s 5 X.b := by
  obtain ⟨ha',hb'⟩ := (h.le (show 3 ≤ 4 by decide)).raise hv ha hb
  exact h.raise hv ha' hb'

end Heat.Helmholtz.Rational
