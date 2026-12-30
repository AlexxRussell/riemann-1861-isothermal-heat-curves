module

public import Heat.Helmholtz.RayGuard

@[expose] public section

/-! A criterion with finitely many integer polynomial equalities and inequalities, with no auxiliary unknowns. -/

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

def sample (z : K → Batch p) (x : Ω) (j) := z j x

lemma input (h : Graph L z) (x : Ω) : Solution L (p x) (mark z x) (sample z x) := by
  let ev := Pi.evalRingHom (fun x => germs (p x)) x
  have eq (q : Poly K) : applyAt (sample z x) q = applyAt z q x := (map_applyAt ev z q).symm
  refine ⟨fun _ => rfl,fun i j => Recovery.unit ?_,fun i j => ?_⟩
  · rw [eq]
    exact (h i j).1 x
  rw [eq,eq]
  exact congrFun (h i j).2 x

def Allows (L : SystemN K) (Q : Finset (Poly K)) (r : Poly K) (y : K → ℝ) :=
  Domain L y ∧ (∀ q ∈ Q, applyAt y q = 0) ∧ applyAt y r ≠ 0

abbrev Result (K : Type) := ∀ o : Point, (K → ℝ) → (K → germs o) → Prop

variable {test : Test K} {goal : Result K}

def Checked (z : K → Batch p) (test : Test K) (goal : Result K) :=
  ∃ L : SystemN K, ∃ Q : Finset (Poly K), ∃ r : Poly K,
    (∀ x, Allows L Q r (mark z x) ∧ Solution L (p x) (mark z x) (sample z x)) ∧
    ∀ o y, Allows L Q r y ↔ ∃! t : K → germs o,
      Solution L o y t ∧ Preserves L z t ∧ evaluate o (test o t) ≠ 0 ∧ goal o y t

lemma checked [Fintype K] (hz : Closed z) (hc : Carries z f test) (hg : Good (readAt p) f)
    (hb : ∀ {I : Type} {s : I → Batch p} {o : Point} {y : K → ℝ}
      {φ : Transfer s o} {t : K → germs o}, (∀ j, Send φ (z j) (t j)) →
      (∀ j, evaluate o (t j) = y j) → evaluate o (test o t) ≠ 0 → goal o y t) :
    Checked z test goal := by
  obtain ⟨L,h⟩ := graph hz
  obtain ⟨Q,hQ⟩ := equation h
  obtain ⟨r,hr⟩ := guard_polynomial h hc
  refine ⟨L,Q,r,fun x => ?_,fun o y => ?_⟩
  · obtain ⟨hd,hq⟩ := (hQ _ _).mp (member h x)
    have hs (j : K) : Send (transfer h x) (z j) (sample z x j) :=
      Send.coord (transfer h x) (.inl j)
    refine ⟨⟨hd,hq,(hr hs (input h x)).mp ?_⟩,input h x⟩
    obtain ⟨_,he⟩ := hc hs
    rw [←he]
    exact hg x
  constructor
  · rintro ⟨hd,hq,hn⟩
    obtain ⟨t,ht,hp,φ,hs⟩ := h.sends ((hQ o y).mpr ⟨hd,hq⟩)
    have hn' := (hr hs ht).mpr hn
    exact ⟨t,⟨ht,hp,hn',hb hs ht.value hn'⟩,fun _ hu => ht.unique hu.1⟩
  rintro ⟨t,⟨ht,hp,hn,_⟩,_⟩
  have hy := h.certify ht hp
  obtain ⟨t',ht',_,φ,hφ⟩ := h.sends hy
  obtain rfl := ht.unique ht'
  exact ⟨ht.domain,((hQ o y).mp hy).2,(hr hφ ht).mp hn⟩

end Ray

end Heat.Helmholtz.Rational
