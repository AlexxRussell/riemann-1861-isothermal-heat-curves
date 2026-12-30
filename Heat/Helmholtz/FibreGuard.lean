module

public import Heat.Helmholtz.FibreDetector

@[expose] public section

/-! An integer polynomial guard in the finite state is enough, independently of control derivatives. -/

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

open Ray (Test Result sectionAt DataRing Extends restrictMap Carries)
open Realize (Send)
variable {test : Ray.Test (Aux K)} {goal : Ray.Result (Aux K)} {hL : Records L a r l}
  {φ : DataRing l (auxiliary L a r l) →+* germs o}

def Admits (hL : Records L a r l) (test : Ray.Test (Aux K)) (q : Poly K) :=
  ∀ {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0}
    {o : Point} {φ : DataRing l (auxiliary L a r l) →+* germs o},
    Lift L l y c Y → Extends hL.quasi (readings l Y) φ → applyAt y q ≠ 0 →
      evaluate o (test o (sectionAt φ)) ≠ 0

theorem guard (hL : Records L a r l) (hk : Known (readAt p) a f)
    (hf : Good (readAt p) f) (ht : Carries (auxiliary L a r l) f test) :
    ∃ q, Good (readAt p) (applyAt a q) ∧ Admits hL test q := by
  obtain ⟨d,q,hd,hq⟩ := hk
  refine ⟨q,hq ▸ hd.mul hf,?_⟩
  intro y c Y o φ h hφ hn
  have hs (j : K) : Send hφ.transfer (a j) (sectionAt φ (core j)) := hφ.sends (core j)
  have he : evaluate o ∘ (sectionAt φ ∘ core) = y := funext fun j =>
    (hφ.initial (core j)).trans (h.start j)
  have h₁ := (Send.polynomial (v:=sectionAt φ ∘ core) hs d).mul (ht hφ.sends)
  have h₂ := Send.polynomial (v:=sectionAt φ ∘ core) hs q
  have hz := congrArg (evaluate o) (h₁.eq h₂ hq)
  rw [map_mul,map_applyAt,map_applyAt,he] at hz
  exact right_ne_zero_of_mul (hz.symm ▸ hn)

end Fibre

end Heat.Helmholtz.Rational
