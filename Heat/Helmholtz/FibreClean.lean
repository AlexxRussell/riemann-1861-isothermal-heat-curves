module

public import Heat.Helmholtz.FibreSlopeTest

@[expose] public section

/-! A slope vanishing at an ordinary point vanishes as a germ for every valid choice of marks. -/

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

open Ray (Seed PairSeed Pattern Readout Extended Coordinate)
variable {t : Pattern} {R : Readout} {e : Test (Extended t)} {r : PairSeed t R}

variable {P : Profiles} {M N : Scalar} {F : Fin t.1.val → Point → ℂ}

lemma Reflects.plot (h : Fits P r.seed) (hF : Reflects r F) (e : Test (Extended t)) :
    Shows (fun y => Fibre.plot P R e y (fun i => F i y))
      (applyAt (start e.order (read r)) e.slope) := by
  let B : Prefix (Extended t) e.order → Scalar :=
    fun j y => start e.order (table P R t y (fun i => F i y)) j
  have hb (j) : Shows (B j) (start e.order (read r) j) := by
    rcases j with j|⟨j,b⟩
    · exact hF.row h (.inr j)
    exact hF.row h (.inl (b,j.val))
  have he : applyAt B e.slope = (fun y => Fibre.plot P R e y (fun i => F i y)) := by
    funext y
    exact map_applyAt (Pi.evalRingHom (fun _ : Point => ℝ) y) B e.slope
  rw [←he]
  exact Shows.polynomial hb e.slope

lemma localize (h : Fits P r.seed) (hm : Shows M r.sheet.m) (hn : Shows N r.sheet.l)
    (e : Test (Extended t)) (hc : Clear (values P R e M N) r.seed.center)
    (hz : evaluate r.seed.center (applyAt (start e.order (read r)) e.slope) = 0) :
    applyAt (start e.order (read r)) e.slope = 0 := by
  choose F hf hg hh using fun i => branches hm hn (r.labels.mark i)
  have hF : Reflects r F := fun i => ⟨hf i,hg i⟩
  obtain ⟨ha,he⟩ := hF.plot h e
  rw [←he]
  apply (Null.zero_iff ha).mpr
  refine hc _ ⟨ha,?_⟩ ?_
  swap
  · rw [←he] at hz
    exact hz
  have ht : ∀ᶠ y in 𝓝 r.seed.center, ∀ i,
      F i y ∈ simple (chosen M N (t.2 i)) y := eventually_all.mpr hh
  filter_upwards [ht] with y hy
  exact ⟨fun i => ⟨_,hy i⟩,rfl⟩

end Fibre

end Heat.Helmholtz.Rational
