module

public import Heat.Helmholtz.TripleExtension

@[expose] public section

/-! Local propagation through Euclidean balls inside a connected open set. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

lemma ball_swap (h : y ∈ ball x R) : x ∈ ball y R := by
  refine ⟨h.1,?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [←neg_sub (y 0),←neg_sub (y 1),←neg_sub (y 2),neg_sq,neg_sq,neg_sq]
  exact h.2

lemma ball_metric : ball x R ⊆ Metric.ball x R := by
  intro y hy
  have hR : 0 < R := hy.1
  have hd : (y 0-x 0)^2+(y 1-x 1)^2+(y 2-x 2)^2 < R^2 := hy.2
  rw [Metric.mem_ball,dist_pi_lt_iff hR]
  intro i
  rw [Real.dist_eq,abs_lt]
  fin_cases i <;> norm_num <;> constructor <;>
    nlinarith [sq_nonneg (y 0-x 0),sq_nonneg (y 1-x 1),sq_nonneg (y 2-x 2)]

lemma room (ho : IsOpen U) (hx : x ∈ U) : ∃ r > 0, ∀ y ∈ ball x r, ball y r ⊆ U := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  refine ⟨δ/2,by positivity,fun y hy z hz => hd ?_⟩
  have ht := (dist_triangle z y x).trans_lt (add_lt_add (Metric.mem_ball.mp (ball_metric hz))
    (Metric.mem_ball.mp (ball_metric hy)))
  rwa [add_halves,←Metric.mem_ball] at ht

lemma connected_propagation (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    {H : Point → Prop} (h : H x)
    (step : ∀ y r, H y → ball y r ⊆ U → ∀ z ∈ ball y r, H z) :
    ∀ y ∈ U, H y := by
  let A := {y | y ∈ U ∧ H y}
  let B := {y | y ∈ U ∧ ¬H y}
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨r,hr,hh⟩ := room ho hy.1
    have hu := hh y (mem_ball hr)
    exact mem_of_superset ((open_ball y r).mem_nhds (mem_ball hr))
      (fun z hz => ⟨hu hz,step y r hy.2 hu z hz⟩)
  have hb : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨r,hr,hh⟩ := room ho hy.1
    exact mem_of_superset ((open_ball y r).mem_nhds (mem_ball hr)) (fun z hz =>
      ⟨hh y (mem_ball hr) hz,fun h' => hy.2 (step z r h' (hh z hz) y (ball_swap hz))⟩)
  have hu : U ⊆ A ∪ B := by
    intro y hy
    by_cases ht : H y
    · exact .inl ⟨hy,ht⟩
    exact .inr ⟨hy,ht⟩
  intro y hy
  by_contra hn
  obtain ⟨z,_,hz,hz'⟩ := hc A B ha hb hu ⟨x,hx,hx,h⟩ ⟨y,hy,hy,hn⟩
  exact hz'.2 hz.2

end Heat.Helmholtz.Taylor
