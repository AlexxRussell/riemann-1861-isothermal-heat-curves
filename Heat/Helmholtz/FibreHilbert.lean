module

public import Heat.Helmholtz.FibreSubstitute

@[expose] public section

/-! A finite ideal in the marked state detects every constraint on the two control functions. -/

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

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

variable {P : Poly (Index K)} {w : Labels → ℤ}

def equations (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3) : Set (Poly K) :=
  {q | ∃ (P : Poly (Index K)) (w : Labels → ℤ),
    applyAt (tower a r l) P = 0 ∧ q = specialize w P}

def Criterion (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3)
    (F : Finset (Poly K)) :=
  (↑F : Set (Poly K)) ⊆ equations a r l ∧
    ∀ y, Free a r l y ↔ ∀ q ∈ F, applyAt y q = 0

lemma free_iff : Free a r l y ↔ ∀ q ∈ equations a r l, applyAt y q = 0 := by
  constructor
  · rintro h _ ⟨P,w,hP,rfl⟩
    rw [specialize_eval]
    exact h _ P hP
  exact fun h u P hP => all_values (fun w => h _ ⟨P,w,hP,rfl⟩) u

theorem criterion [Finite K] (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3) :
    ∃ F, Criterion a r l F := by
  let E := equations a r l
  obtain ⟨F,hF,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=Poly K) E).mp
    (IsNoetherian.noetherian _)
  refine ⟨F,hF,fun y => free_iff.trans ⟨fun h q hq => h q (hF hq),fun h q hq => ?_⟩⟩
  have ht : Submodule.span (Poly K) E ≤ RingHom.ker (applyAt y) := by
    rw [he]
    exact Submodule.span_le.mpr fun f hf => RingHom.mem_ker.mpr (h f hf)
  exact RingHom.mem_ker.mp (ht (Submodule.subset_span hq))

end Fibre

end Heat.Helmholtz.Rational
