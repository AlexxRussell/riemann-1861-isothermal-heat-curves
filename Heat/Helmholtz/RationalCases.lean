module

public import Heat.Helmholtz.RationalFields

@[expose] public section

/-! The finite ordinary strata are exhausted by the four reconstruction tests. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

variable {k : ChartType}

open Line (evaluate)
open Recovery (Cover)
variable {o : Point} {Y : Model o} {M : Law}

lemma primary_test (hs : System M Y) (h : Singular.Ordinary Y) (hd : Singular.singular Y)
    (he : ¬ Singular.exceptional Y) : ∃ i, Test Y i := by
  by_cases hi : Singular.isotropic Y
  · exact ⟨1,show Primary Y from ⟨hd,h.primary hi,he⟩⟩
  exact ⟨0,Singular.injective hs hd hi he⟩

lemma nonsingular_test (hs : System M Y) (h : Roots.Ordinary Y)
    (hd : evaluate o (Singular.det Y) ≠ 0) (he : ¬ Roots.Resonance Y) : ∃ i, Test Y i := by
  have hn : Roots.coeff Y.U 0 0 ≠ Singular.pivot Y ^ 2 := by
    rw [Singular.det,map_sub,map_pow,sub_ne_zero] at hd
    exact hd
  rcases h.2 with hz|hz
  · exact ⟨2,show Nonsingular Y from ⟨hn,hz,he⟩⟩
  refine ⟨0,show Recovery.Injective Y from ?_⟩
  intro A B hK
  refine Roots.detect hs hK ?_ he hn
  intro ζ hr hb
  exfalso
  apply hz
  apply Complex.ofReal_injective
  rw [hr.tilt_eq,hr.tilt hs hn hb,zero_mul,Complex.ofReal_zero]

lemma resonance_test (hs : System M Y) (h : Elliptic.Ready Y) (hr : Roots.Resonance Y)
    (hn : ¬ Elliptic.ExactField Y) : ∃ i, Test Y i := by
  obtain ⟨ζ,hz,hb,hc,ht⟩ := hr
  obtain ⟨z,hx,_,hk⟩ := Elliptic.select h hs hz hb hc ht
  refine ⟨3,show Defective Y from ⟨z,hx,?_⟩⟩
  intro hh
  apply hn
  refine ⟨z,hx,?_⟩
  have hq := congrArg (Elliptic.ev o) (hx.defect_eq hs)
  rw [map_mul,hh,mul_zero] at hq
  apply (hx.denom_unit hs).mul_left_cancel
  rw [hx.defect_eq hs,hk.resolve_right (not_not.mpr hq.symm),mul_zero]

end Heat.Helmholtz.Rational
