module

public import Heat.Helmholtz.StiffPowers

@[expose] public section

/-! The fourth and sixth jets suffice for rational closure in every marked fixed-direction chart. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}

open Ray (Tensor Path Top packet)
open Conic (RingC)
open ScalarJet (P R)
variable {T : Tensor 5}

open Line (expand)
variable {ι : Type*} {U : ι → Batch p} {Y : ι → germs (p x)} {L : germs (p x)}

open ScalarJet (GA lift cvanish ell grow combine act contract)
open Ray (Firm Disc Stable Family valueC formal partialC)
variable {z : ComplexBatch p} {Q : ι → Ray.Family p}


theorem marked_rigid {b : Bool} (h : Visible s D k) (hz : Reads s z) (hm : Marked D z b) :
    Rigid s D x := by
  intro w hv A ha ht
  apply Conic.recover ht.trace ht.low
  intro i hi
  rw [←Conic.form_X]
  cases b with
  | false =>
    obtain ⟨h₁,h₂⟩ := simple_powers h hz hm hv ha ht
    have he : ScalarJet.Simple (D.field x) (z x) := hm x
    exact ScalarJet.simple_span (d:=9) (by decide) he.value he.slope (ScalarJet.P_degree _ _)
      h₁ h₂ ht.quadratic _ (by simpa using hi)
  | true =>
    obtain ⟨h₁,h₂⟩ := double_powers h hz hm hv ha ht
    exact ScalarJet.double_span (d:=10) (by decide) h₁ h₂ _ (by simpa using hi)

theorem marked [Finite I] {b : Bool} (h : Visible s D 7) (hz : Reads s z) (hm : Marked D z b) :
    Jet s 5 D.r ∧ Visible s D 9 ∧ Jet s 1 (re z) ∧ Jet s 1 (im z) := by
  obtain ⟨hr,hh⟩ := determine h (fun _ => marked_rigid h hz hm)
  exact ⟨hr,hh,mark_jet h hm hz⟩

end Stiff

end Heat.Helmholtz.Rational
