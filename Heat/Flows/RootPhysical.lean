module

public import Heat.Flows.RootSolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}

variable {p q ℓ m : ℝ} {P : Correction} {l : Labels → ℝ}


theorem physical (hm : Model f g 4 d cross (base k ℓ m l)) (hk : k ≠ 0)
    (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hr : ∀ z ∈ B, regular f g z) (hv : ∀ x ∈ B, globalRank f g B x = 2)
    (he : Six.Pencil.Fits B f g E) (hi : IsOpen I) (hj : IsPreconnected I)
    (hs : s ∈ I) (hP : Particular s d k ℓ m P) :
    solves B E I u ↔ ∃ p q W, HeatOn (f '' B) I radius 4 W ∧
      ∀ t ∈ I, ∀ x ∈ B, u t x = W t (f x) + P p q t (f x) +
        sq (linear s d ℓ p q t) q (g x) := by
  obtain ⟨hO,hC⟩ := domain hm ho hc hr
  have hK : IsConnected (pair f g '' B) := ⟨hn.image _,hC⟩
  rw [reduction hm ho hc hr hv he hi]
  constructor
  · rintro ⟨F,hF,hq,hu⟩
    obtain ⟨p,q,W,hW,hw⟩ := (profile hO hK hi hj hs hk hP).mp ⟨hF,hq⟩
    rw [fst_image] at hW
    exact ⟨p,q,W,hW,fun t ht x hx => (hu t ht hx).trans (hw t ht (mem_image_of_mem _ hx))⟩
  rintro ⟨p,q,W,hW,hu⟩
  rw [←fst_image f g] at hW
  obtain ⟨hF,hq⟩ := (profile (l := l) (F := extension P s d ℓ p q W) hO hK hi hj hs hk hP).mpr
    ⟨p,q,W,hW,fun _ _ _ _ => rfl⟩
  exact ⟨_,hF,hq,fun t ht x hx => hu t ht x hx⟩

end Root
end Split
end Heat.Flows
