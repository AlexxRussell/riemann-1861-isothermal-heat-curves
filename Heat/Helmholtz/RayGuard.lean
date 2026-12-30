module

public import Heat.Helmholtz.RayField

@[expose] public section

/-! Transport a nonzero differential polynomial guard and clear the denominators in its real marked value. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

abbrev Test (K : Type) := ∀ o : Point, (K → germs o) → germs o

def Carries (z : K → Batch p) (f : Batch p) (test : Test K) :=
  ∀ {I : Type} {s : I → Batch p} {o : Point} {φ : Transfer s o} {t : K → germs o},
    (∀ j, Send φ (z j) (t j)) → Send φ f (test o t)

variable {test : Test K}

lemma carries_mem (h : Graph L z) (hc : Carries z f test) :
    f ∈ Realize.algebra (extend L z) := by
  by_cases he : Nonempty Ω
  · obtain ⟨x⟩ := he
    have hs (j : K) : Send (transfer h x) (z j) (z j x) :=
      Send.coord (transfer h x) (.inl j)
    exact (hc hs).choose
  have h₀ : f = 0 := funext fun x => (he ⟨x⟩).elim
  rw [h₀]
  exact (Realize.algebra _).zero_mem

lemma guard_polynomial (h : Graph L z) (hc : Carries z f test) :
    ∃ q : Poly K, ∀ {o : Point} {y : K → ℝ} {t : K → germs o}
      {φ : Transfer (extend L z) o}, (∀ j, Send φ (z j) (t j)) → Solution L o y t →
       (evaluate o (test o t) ≠ 0 ↔ applyAt y q ≠ 0) := by
  obtain ⟨g,hg⟩ := carries_mem h hc
  obtain ⟨d,q,hq⟩ := Realize.fraction L g
  refine ⟨q,?_⟩
  intro o y t φ hs ht
  have ht' : applyAt (extend L t) g = test o t :=
    (Send.polynomial (sends_extended h hs ht) g).eq (hc hs) hg
  obtain ⟨hd,he⟩ := hq y ht.domain
  rw [←he,←ht',map_applyAt,ht.evaluate]
  exact ⟨mul_ne_zero hd,fun hh => right_ne_zero_of_mul hh⟩

end Ray

end Heat.Helmholtz.Rational
