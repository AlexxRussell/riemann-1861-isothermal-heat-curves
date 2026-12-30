module

public import Heat.Helmholtz.RayVisible

@[expose] public section

/-! An arbitrary rationally closed finite state yields a finite polynomial test and a unique germ. The recorded mark may be moved to any prescribed spatial center. -/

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

def Closed (z : K → Batch p) := ∀ j, Jet z 1 (z j)

def mark (z : K → Batch p) (x : Ω) (j : K) := readAt p x (z j)

lemma graph (h : Closed z) : ∃ L : SystemN K, Graph L z := by
  have ht (i j) : Known (readAt p) z (d i (z j)) := (h j).lower i
  unfold Known at ht
  choose D N hd hn using ht
  exact ⟨⟨D,N⟩,fun i j => ⟨hd i j,hn i j⟩⟩

def transfer (h : Graph L z) (x : Ω) : Transfer (extend L z) (p x) :=
  ⟨h.invariant,(Pi.evalRingHom (fun x => germs (p x)) x).comp
     (Realize.algebra (extend L z)).subtype,fun _ _ => rfl⟩

lemma member (h : Graph L z) (x : Ω) : Starts L z (p x) (mark z x) :=
  ⟨transfer h x,fun _ => rfl⟩

lemma sends_extended {φ : Transfer (extend L z) o} (h : Graph L z)
    (hs : ∀ j, Send φ (z j) (t j)) (ht : Solution L o y t) :
    ∀ j, Send φ (extend L z j) (extend L t j) := by
  rintro (j|⟨i,j⟩)
  · exact hs j
  have h₁ := Send.coord φ (.inr (i,j))
  have h₂ := ((Send.polynomial hs _).mul h₁).eq (Send.one _) (h.inverse i j)
  have hh := (ht.den i j).mul_left_cancel
    (h₂.trans (Ring.mul_inverse_cancel _ (ht.den i j)).symm)
  rw [hh] at h₁
  exact h₁

lemma equation [Fintype K] (h : Graph L z) :
    ∃ Q : Finset (Poly K), ∀ o y, Starts L z o y ↔
      Domain L y ∧ ∀ q ∈ Q, applyAt y q = 0 := by
  obtain ⟨P,hP⟩ := h.finite
  obtain ⟨Q,hQ⟩ := Realize.clear L P
  refine ⟨Q,fun o y => ?_⟩
  constructor
  · intro hy
    obtain ⟨t,ht,_⟩ := h.solution hy
    exact ⟨ht.domain,(hQ y ht.domain).mp ((hP o y).mp hy)⟩
  rintro ⟨hd,hq⟩
  exact (hP o y).mpr ((hQ y hd).mpr hq)

end Ray

end Heat.Helmholtz.Rational
