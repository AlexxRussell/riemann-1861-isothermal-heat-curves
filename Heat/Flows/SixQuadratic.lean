module

public import Heat.Flows.SixModels
public import Heat.Flows.SixEigen

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic
open Six FiniteHeat Thermal

variable {B : Set Point} {a b p q : ℝ} {I : Set ℝ} {s : ℝ}
    {E : Point → Point → Prop} {w : ℝ → Scalar}

/-- Both fibre conventions give the same unique formula for every
initial time. In particular the dimension is six on the entire interval. -/
def SixSolutions (B : Set Point) (f g : Scalar) (m : Pencil) : Prop :=
  ∀ {E : Point → Point → Prop} {I : Set ℝ} {s : ℝ}, Pencil.Fits B f g E →
    IsOpen I → IsPreconnected I → s ∈ I →
    Dimension B I (solves B E I) 6 ∧
      ∀ w, solves B E I w ↔ ∃! v : Coeff 6, Snapshot.Agrees B I w (m.temperature f g s v)

lemma six_of_chart {f g : Scalar} {m : Pencil} (hm : m.regular)
    (h : m.Chart B f g) (hc : IsConnected B) : SixSolutions B f g m :=
  fun he hi hj ht =>
    ⟨m.dimension hm h hc he hi ⟨⟨_,ht⟩,hj⟩,fun _ => m.solution hm h hc he hi hj ht⟩

theorem D.six (ho : IsOpen B) (hc : IsConnected B)
    (hr : ∀ z ∈ B, regular (D.x p) (D.y q) z)
    (hp : p ≠ 0) (hq : q ≠ 0) (hx : p+1 ≠ 0) (hy : q+1 ≠ 0)
    (hs : p+q ≠ 0) (hd : 1+p+q ≠ 0) : SixSolutions B (D.x p) (D.y q) (D.pencil6 p q) :=
  six_of_chart (D.pencil6_regular.mpr ⟨hp,hq,hx,hy,hs,hd⟩) (D.pencil6_chart ho hp hq hr) hc

theorem Q.six (ho : IsOpen B) (hc : IsConnected B)
    (hr : ∀ z ∈ B, regular (Q.x a) (Q.y b) z)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0) :
    SixSolutions B (Q.x a) (Q.y b) (Q.pencil6 a b) :=
  six_of_chart (Q.pencil6_regular.mpr ⟨ha,hb,hs⟩) (Q.pencil6_chart ho ha hr) hc

end Quadratic
end Heat.Flows
