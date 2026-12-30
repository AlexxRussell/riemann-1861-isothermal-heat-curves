module

public import Heat.Flows.SheetFrame

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat Thermal Heat.Helmholtz Heat.Helmholtz.Fiber
variable {B : Set Point} {a b : Scalar} {E : Point → Point → Prop} {x y : Point} {ho : IsOpen B}

open Snapshot Fixed Quadratic
variable {I : Set ℝ} {F G : Scalar}

theorem four (h : Chart B a b) (hi : IsOpen I) (hc : IsPreconnected B)
    (hx : x ∈ B) (hy : y ∈ fibre a b B x)
    (hz : ∀ d, ¬ Z₀ B (fibres a b) I a b x d)
    (hn : ¬ ∃ r : ℝ, gram a b x = r • gram a b y) :
    Nonempty (Fields.Observation (generator h.dom (fibres a b)) 4) := by
  obtain ⟨u,v,hu,hv,t,ht,s,hs,hr⟩ := local_pair h hx hz
  have hf : slice B a b I (u t) := ⟨u,hu,t,ht,rfl⟩
  have hg : slice B a b I (v s) := ⟨v,hv,s,hs,rfl⟩
  obtain ⟨D,hD⟩ := frames h hi hx hf hg hr
  obtain ⟨L,hl⟩ := section_at (hD x (self_mem_fibre hx _ _)).1 hr rfl
  obtain ⟨M,hm⟩ := section_at (hD y hy).1 (hD y hy).2.1 (hD y hy).2.2
  apply L.detect h.dom hc M
  rw [hl,hm]
  exact distinct h hi hx hy hf hg hr hn


open Fields

theorem rank_bound (h : Chart B a b) (hc : IsPreconnected B) (hx : x ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hr : ∀ z ∈ B, ∀ v, direction a b z v → small B (fibres a b) I z v 3)
    {k : ℕ} (hd : Nonempty (Observation (generator h.dom (fibres a b)) k)) :
    FiniteDimensional ℝ (space h.dom hi (fibres a b)) ∧
      Module.finrank ℝ (space h.dom hi (fibres a b)) ≤ 1+3*k := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨P,hm,hp,_,hu,hf,hq⟩ := rank_three h hc hx hi hj ht hr
  obtain ⟨o⟩ := hd
  let r : I := ⟨t,ht⟩
  have hb := (o.pull (atTime _ _ _ r) (hu r)
    (A := Fields.D h.dom hi (fibres a b)) (fun _ => rfl)).bound hm hf hq
  exact ⟨hb.1,hb.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)⟩

/-- The coprime-symbol bound for a fixed C² system. One regular fibre
with two nonproportional Gram matrices suffices. -/
theorem thirteen (h : Chart B a b) (hc : IsPreconnected B) (hx : x ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hr : ∀ z ∈ B, ∀ v, direction a b z v → small B (fibres a b) I z v 3)
    (hz : ∀ d, ¬ Z₀ B (fibres a b) I a b x d)
    (hy : y ∈ fibre a b B x) (hn : ¬ ∃ r : ℝ, gram a b x = r • gram a b y) :
    FiniteDimensional ℝ (space h.dom hi (fibres a b)) ∧
      Module.finrank ℝ (space h.dom hi (fibres a b)) ≤ 13 :=
  rank_bound h hc hx hi hj ht hr (four h hi hc hx hy hz hn)

end TwoSheet
end Heat.Flows
