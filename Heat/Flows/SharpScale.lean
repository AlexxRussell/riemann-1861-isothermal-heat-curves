module

public import Heat.Flows.SharpDiagonal
public import Heat.Flows.SplitRebase

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


theorem normalized (ha : a ≠ 0) :
    X a b = mix (D.x (b/a)) (D.y c) a 0 0 ∧ Y c = mix (D.x (b/a)) (D.y c) 0 1 0 := by
  constructor <;> funext z
  · simp [mix,X,D.x]
    field_simp
  simp [mix,Y]

lemma transfer (ha : a ≠ 0)
    (he : Six.Pencil.Fits B (X a b) (Y c) E) :
    Six.Pencil.Fits B (D.x (b/a)) (D.y c) E := by
  obtain ⟨hx,hy⟩ := normalized (b := b) (c := c) ha
  rw [hx,hy] at he
  exact Split.transfer he (fun _ _ => mix.same_fibre (by simpa using ha))

lemma submersion (ha : a ≠ 0) :
    regular (X a b) (Y c) x ↔ regular (D.x (b/a)) (D.y c) x := by
  obtain ⟨hx,hy⟩ := normalized (b := b) (c := c) ha
  rw [hx,hy]
  exact mix.reg (D.x_data _).smooth (D.y_data _).smooth (by simpa using ha)

lemma ranks (ho : IsOpen B) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x ∈ B) (hr : regular (X a b) (Y c) x) : TwoRanks (X a b) (Y c) B x := by
  have hn := D.ranks ho hx (div_ne_zero hb ha) hc ((submersion ha).mp hr)
  obtain ⟨h₁,h₂⟩ := normalized (b := b) (c := c) ha
  rw [h₁,h₂]
  have he := mix.ranks (B := B) (x := x) (c := 0) (j := 0)
    (D.x_data (b/a)).smooth (D.y_data c).smooth (show a*1-0*0 ≠ 0 by simpa using ha)
  exact ⟨he.1.trans hn.1,he.2.trans hn.2⟩

theorem scaled_six (ho : IsOpen B) (hn : IsConnected B) (ha : a ≠ 0)
    (hr : ∀ x ∈ B, regular (X a b) (Y c) x) (hp : (D.pencil6 (b/a) c).regular)
    (he : Six.Pencil.Fits B (X a b) (Y c) E) (hi : IsOpen I) (hj : IsPreconnected I)
    (hs : s ∈ I) :
    Dimension B I (solves B E I) 6 ∧
      ∀ T, solves B E I T ↔ ∃! v : Coeff 6, Snapshot.Agrees B I T
        ((D.pencil6 (b/a) c).temperature (D.x (b/a)) (D.y c) s v) := by
  have h := D.pencil6_regular.mp hp
  exact six_of_chart hp (D.pencil6_chart ho h.1 h.2.1
    (fun _ hx => (submersion ha).mp (hr _ hx))) hn (transfer ha he) hi hj hs

end Sharp
end Heat.Flows
