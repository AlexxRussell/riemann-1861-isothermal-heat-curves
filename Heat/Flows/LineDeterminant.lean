module

public import Heat.Flows.LineChart
public import Heat.Flows.SnapshotRegimes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace LineChart
open Snapshot Heat.Helmholtz

variable {B : Set Point} {f g a : Scalar} {p : Point}
    {A D : Labels → Point} {W V : Labels → Labels}

lemma toChart (h : LineChart B f g A D W V) : Chart B f g :=
  ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,fun _ hx => (h.second _ hx).contDiffAt,h.reg⟩

/-- Differentiate the line coefficient along the fibre, keeping the
base and symbol fixed. Neither needs to be differentiated in the label plane. -/
lemma first_eq (h : LineChart B f g A D W V) (hp : p ∈ B)
    (ha : DifferentiableAt ℝ a p)
    (he : ∀ y ∈ arc f g B p, gram f g y = A (pair f g y) + a y • D (pair f g y)) :
    Heat.Helmholtz.first f g p = Z f g a p • D (pair f g p) := by
  let G := fun y => A (pair f g p) + a y • D (pair f g p)
  have hd : DifferentiableAt ℝ G p := (differentiableAt_const _).add (ha.smul_const _)
  have ht := h.toChart.Z_congr hp (gram_differentiable (h.toChart.left _ hp)
    (h.toChart.right _ hp)) hd (fun y hy => by
      rw [he y hy,pair_eq_iff.mpr (on_arc hy).2])
  exact ht.trans ((Z_line f g hd).unique
    (((Z_line f g ha).smul_const _).const_add _))

theorem determinant (h : LineChart B f g A D W V) (hp : p ∈ B)
    (ha : DifferentiableAt ℝ a p)
    (he : ∀ y ∈ arc f g B p, gram f g y = A (pair f g y) + a y • D (pair f g y)) :
    jetDisc f g p = (Z f g a p)^2 * disc (D (pair f g p)) := by
  rw [jetDisc,h.first_eq hp ha he,disc_smul]

theorem region_iff (h : LineChart B f g A D W V) (hp : p ∈ B) {ε : ℝ} :
    p ∈ region f g B ε ↔ 0 < ε * disc (D (pair f g p)) := by
  have line (y : Point) (hy : y ∈ arc f g B p) :
      ∃ t : ℝ, gram f g y - gram f g p = t • D (pair f g p) := by
    obtain ⟨r,hr,_⟩ := h.image _ (on_arc hy).1
    obtain ⟨s,hs,_⟩ := h.image _ hp
    refine ⟨r-s,?_⟩
    rw [hr,hs,pair_eq_iff.mpr (on_arc hy).2,sub_smul]
    abel
  constructor
  · rintro ⟨_,y,hy,hs⟩
    obtain ⟨t,he⟩ := line y hy
    rw [he,disc_smul,mul_left_comm] at hs
    exact pos_of_mul_pos_right hs (sq_nonneg t)
  intro hs
  have hr := h.varies B Subset.rfl h.dom p hp
  obtain ⟨y,hy,hn⟩ := ((rank_two_test (mem_arc f g hp)).mp hr).1
  obtain ⟨t,he⟩ := line y hy
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at he
    exact hn (sub_eq_zero.mp he)
  refine ⟨hp,y,hy,?_⟩
  rw [he,disc_smul,mul_left_comm]
  exact mul_pos (sq_pos_of_ne_zero ht) hs

end LineChart
end Heat.Flows
