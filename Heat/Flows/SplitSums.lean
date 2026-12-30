module

public import Heat.Flows.SplitUnique
public import Heat.Flows.SplitRebase

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}


def Sums (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) (f g : Scalar)
    (a b : ℝ → ℝ) (c d s r : ℝ) : Prop :=
  ∃ W V, HeatOn (f '' B) I a c W ∧ HeatOn (g '' B) I b d V ∧ W s r = 0 ∧
    ∀ t ∈ I, ∀ x ∈ B, u t x = W t (f x) + V t (g x)

theorem sums {r : ℝ} (hm : Model f g c d cross (diagonals a b))
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ z ∈ B, regular f g z)
    (hv : ∀ x ∈ B, globalRank f g B x = 2) (he : Six.Pencil.Fits B f g E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hx : r ∈ f '' B) :
    solves B E I u ↔ Sums B I u f g a b c d s r := by
  obtain ⟨hO,hC⟩ := domain hm ho hc hr
  have hz : r ∈ proj 0 (pair f g '' B) := by rwa [fst_image]
  have hb : B.Nonempty := by obtain ⟨x,hy,_⟩ := hx; exact ⟨x,hy⟩
  have hn : IsConnected (pair f g '' B) :=
    ⟨hb.image _,hC⟩
  rw [reduction hm ho hc hr hv he hi]
  constructor
  · rintro ⟨F,hF,hq,hu⟩
    obtain ⟨W,V,hW,hV,h₀,hw⟩ := (mixed_iff hO hn hi hj hs hz).mp ⟨hF,hq⟩
    rw [fst_image] at hW
    rw [snd_image] at hV
    exact ⟨W,V,hW,hV,h₀,fun t ht x hy => (hu t ht hy).trans (hw t ht (mem_image_of_mem _ hy))⟩
  rintro ⟨W,V,hW,hV,h₀,hu⟩
  rw [←fst_image f g] at hW
  rw [←snd_image f g] at hV
  obtain ⟨hF,hq⟩ := (mixed_iff (F := mixed W V) hO hn hi hj hs hz).mpr
    ⟨W,V,hW,hV,h₀,fun _ _ _ _ => rfl⟩
  exact ⟨_,hF,hq,fun t ht x hy => hu t ht x hy⟩

end Split
end Heat.Flows
