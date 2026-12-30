module

public import Heat.Flows.SharedKernel
public import Heat.Flows.PencilScore

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

open Axis
namespace Pencil

variable {i b c d e k u v w : ℝ}

lemma diagonal_test (x l : Point) (hs : score (diagonal x) = 0)
    (h : Test (poly (x 0) 0 0 0 (x 1) (x 2) (l 0) (l 1) (l 2))
      (poly i b c d e k u v w)) :
    Listed (poly (x 0) 0 0 0 (x 1) (x 2) (l 0) (l 1) (l 2)) (poly i b c d e k u v w) := by
  rcases diagonal_zero x hs with h₀|h₀|h₀
  · rw [h₀.1] at h ⊢
    exact Axis.sorted h h₀.2
  · have hm : Move (poly (x 0) 0 0 0 (x 1) (x 2) (l 0) (l 1) (l 2))
        (poly i b c d e k u v w)
        (lead (x 0) (x 2) (l 0) (l 2) (l 1)) (poly i c b d k e u w v) := by
      refine .source flipYZ (fun p => ?_) (fun p => ?_) <;>
        simp [lead,poly,flipYZ_act,h₀.1] <;> ring
    exact hm.back (Axis.sorted (hm.test poly_smooth poly_smooth h) h₀.2)
  have hm : Move (poly (x 0) 0 0 0 (x 1) (x 2) (l 0) (l 1) (l 2))
      (poly i b c d e k u v w)
      (lead (x 1) (x 2) (l 1) (l 2) (l 0)) (poly e d b c k i v w u) := by
    refine .source cycle (fun p => ?_) (fun p => ?_) <;>
      simp [lead,poly,cycle_act,h₀.1] <;> ring
  exact hm.back (Axis.sorted (hm.test poly_smooth poly_smooth h) h₀.2)


lemma first_selected (f g : Form) (h : Test f.value g.value) (hz : score f.A = 0) :
    Listed f.value g.value := by
  have hs : Heat.Normal.Sym f.A := fun i j => (congrFun (congrFun f.symm.eq i) j).symm
  obtain ⟨A,ha,⟨x,hx⟩,_⟩ := Heat.Normal.joint_diagonal hs hs rfl
  let R : Motion := ⟨A,0,ha⟩
  let F := f.moved R
  have hd : F.A = diagonal x := hx
  have hscore : score (diagonal x) = 0 := by
    rw [← hd]
    exact (score_conj f.A A ha).trans hz
  obtain ⟨i,b,c,d,e,k,u,v,w,hm⟩ := f.coord g R
  have hh : Move F.value (poly i b c d e k u v w)
      (poly (x 0) 0 0 0 (x 1) (x 2) (F.l 0) (F.l 1) (F.l 2))
      (poly i b c d e k u v w) := by
    refine .target 1 0 (-F.c) 0 1 0 (by norm_num) (fun p => ?_) (by simp)
    simpa [hd,diagonal_apply,sub_eq_add_neg] using F.as_poly p
  exact (hm.trans hh).back
    (diagonal_test x F.l hscore ((hm.trans hh).test f.smooth g.smooth h))

end Pencil

theorem Form.necessity (f g : Form) (h : Test f.value g.value) :
    Listed f.value g.value := by
  obtain ⟨r,s,hr,h₀⟩ := Pencil.pencil_root f.A g.A
  have hm : Move f.value g.value (f.mixForm g r s).value (f.mixForm g (-s) r).value := by
    refine .target r s 0 (-s) r 0 ?_ (by simp [Form.mix_value]) (by simp [Form.mix_value])
    linarith
  exact hm.back (Pencil.first_selected _ _ (hm.test f.smooth g.smooth h) h₀)

/-- On any nonempty open convex part of the regular set, either
notion of constant rank two gives the same nine families, with a
single rigid motion and a single affine relabelling on all of space. -/
theorem Form.classification (f g : Form) {B : Set Point}
    (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hr : ∀ p ∈ B, regular f.value g.value p) :
    ((∀ p ∈ B, arcRank f.value g.value B p = 2) ↔ Listed f.value g.value) ∧
      ((∀ p ∈ B, globalRank f.value g.value B p = 2) ↔ Listed f.value g.value) := by
  constructor
  · exact ⟨fun h => f.necessity g (test_of_ranks ho hc hn hr (fun p hp => .inl (h p hp))),
      fun h _ hp => (h.ranks f.smooth g.smooth ho hc hr hp).1⟩
  exact ⟨fun h => f.necessity g (test_of_ranks ho hc hn hr (fun p hp => .inr (h p hp))),
    fun h _ hp => (h.ranks f.smooth g.smooth ho hc hr hp).2⟩

end Quadratic

end Heat.Flows
