module

public import Heat.Helmholtz.RayAxisData

@[expose] public section

/-! An admissible line table gives one and only one compatible three-variable analytic germ map. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Heat.Helmholtz.Rational.Cauchy (First Law Along Admissible axial)
open Realize (Invariant gen Transfer Send)
variable {l : Fin 3} {K : Type} {a : K → Batch p} {c : Bool → Batch p}

variable {o : Point} {y : K × ℕ → ℝ} {χ : DataRing l a →+* ℝ}


open Realize (Horizontal)
variable {φ ψ : DataRing l a →+* germs o}

def Extends (h : Quasi l a) (y : K × ℕ → ℝ) (φ : DataRing l a →+* germs o) :=
  Values ((evaluate o).comp φ) y ∧
    Horizontal (h.invariant.space ((evaluate o).comp φ)) o φ

def Extends.transfer {h : Quasi l a} (hφ : Extends h y φ) :
    Transfer (data l a) o := ⟨h.invariant,φ,hφ.2.deriv⟩

lemma Extends.consistent {h : Quasi l a} (hφ : Extends h y φ) [Fintype K] :
    Consistent l a y := by
  refine ⟨lift_values.mpr ⟨_,hφ.1⟩,(admissibility h hφ.1).mpr ?_⟩
  exact Cauchy.line_condition _ _ hφ.2

lemma Extends.unique {h : Quasi l a} (hφ : Extends h y φ) (hψ : Extends h y ψ) : φ = ψ := by
  have hχ := unique_values hφ.1 hψ.1
  have hb := hφ.2
  rw [hχ] at hb
  apply RingHom.ext
  intro b
  exact (hb.spec b).unique (hψ.2.spec b)

theorem Quasi.realize [Fintype K] (h : Quasi l a) (o : Point) :
    Consistent l a y ↔ ∃! φ : DataRing l a →+* germs o, Extends h y φ := by
  constructor
  · rintro ⟨hp,hy⟩
    obtain ⟨χ,hχ⟩ := lift_values.mp hp
    have hg := (h.law χ).criterion (by rw [h.axial];exact Realize.generated _) o
    obtain ⟨φ,hφ,_⟩ := hg.mp ((admissibility h hχ).mp hy)
    have he : (evaluate o).comp φ = χ := RingHom.ext hφ.value
    have ht : Extends h y φ := by
      rw [Extends,he]
      exact ⟨hχ,hφ⟩
    exact ⟨φ,ht,fun _ hs => hs.unique ht⟩
  rintro ⟨φ,hφ,_⟩
  exact hφ.consistent

def origin (l : Fin 3) (a : K → Batch p) (x : Ω) := mark (data l a) x

def inclusion (l : Fin 3) (a : K → Batch p) (x : Ω) : DataRing l a →+* germs (p x) :=
  (Pi.evalRingHom (fun x => germs (p x)) x).comp (DataRing l a).subtype

lemma exact_at (h : Quasi l a) (x : Ω) : Extends h (origin l a x) (inclusion l a x) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

end Ray

end Heat.Helmholtz.Rational
