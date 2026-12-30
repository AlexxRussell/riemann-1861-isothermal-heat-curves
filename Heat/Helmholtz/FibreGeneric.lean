module

public import Heat.Helmholtz.FibreClean

@[expose] public section

/-! A common dense open locus suffices for all finite lists of promoted obstructions and every choice of marks. -/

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

def Safe (P : Profiles) (R : Readout) (Z : Finset (Test (Extended t))) (o : Point) :=
  ∀ r : PairSeed t R, r.seed.center = o → Fits P r.seed → Clean Z r

lemma safety (P : Profiles) (R : Readout) (Z : Finset (Test (Extended t))) :
    ∀ᶠ x in residual Point, ∀ᶠ y in 𝓝 x, Safe P R Z y := by
  let M := slope (P.wave 0) (P.wave 1) (P.wave 2)
  let N := incline (P.wave 0) (P.wave 1) (P.wave 2)
  have hh : ∀ᶠ x in residual Point, ∀ᶠ y in 𝓝 x,
      ∀ e : ↥Z, ∀ i, Clear (values P R e.val (M i) (N i)) y := by
    have he (e : ↥Z) (i : Fin 3) := clears (finite_values P R e.val (M i) (N i))
    simp only [eventually_all]
    exact fun e i => he e i
  filter_upwards [hh] with x hx
  filter_upwards [hx] with y hy r he h e hm hz
  obtain ⟨i,ha,hb⟩ := pivot r.sheet (h.2 0) (h.2 1) (h.2 2)
  subst y
  exact localize h ha hb e (hy ⟨e,hm⟩ i) hz

abbrev Menu := ∀ t : Pattern, Readout → Finset (Test (Extended t))
abbrev Equations := ∀ t : Pattern, Readout → Finset (Poly (Extended t))

def AllSafe (P : Profiles) (Z : Menu) (y : Point) :=
  ∀ t R, Safe P R (Z t R) y

theorem common (P : Profiles) (Z : Menu) {B : Set Point} (ho : IsOpen B) :
    Generic B (AllSafe P Z) := by
  have hh : ∀ᶠ x in residual Point, ∀ᶠ y in 𝓝 x, AllSafe P Z y := by
    unfold AllSafe
    simp only [eventually_all]
    exact fun t R => safety P R (Z t R)
  let U := interior {y | AllSafe P Z y}
  have hd : Dense U :=
    dense_of_mem_residual (hh.mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx)
  refine ⟨B ∩ U,ho.inter isOpen_interior,inter_subset_left,?_,fun _ hx => interior_subset hx.2⟩
  intro x hx
  rw [mem_closure_iff_frequently]
  exact ((mem_closure_iff_frequently.mp (hd x)).and_eventually
    (ho.eventually_mem hx)).mono fun _ h => ⟨h.2,h.1⟩

end Fibre

end Heat.Helmholtz.Rational
