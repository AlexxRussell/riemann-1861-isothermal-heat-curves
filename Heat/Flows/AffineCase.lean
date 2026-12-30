module

public import Heat.Flows.Reframe
public import Heat.Normal.Householder

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

lemma first_smooth (sq : Bool) : ContDiff ℝ 2 (P.first sq) := by
  rw [← plane_value]
  exact Form.smooth _

lemma one_axis {a b c d e f u v w : ℝ}
    (h : Test (P.first false) (poly a b c d e f u v w)) :
    Listed (P.first false) (poly a b c d e f u v w) := by
  obtain ⟨r,s,hr,B,C,E,F,V,W,he⟩ := transverse a b c d e f u v w
  have hm : Move (P.first false) (poly a b c d e f u v w) (P.first false)
      (poly a B C 0 E F u V W) :=
    .source (turn r s hr 0) (by simp [P.first,P.axis,turn_act]) he
  exact hm.back (Slices.listed (hm.test (first_smooth _) poly_smooth h))

lemma align (l : Point) (hl : l ≠ 0) :
    ∃ (R : Motion) (r : ℝ), 0 < r ∧ ∀ p, l ⬝ᵥ R.act p = r*p 0 := by
  obtain ⟨A,r,ha,hr,he⟩ := Heat.Normal.axis_matrix l hl
  let S : Motion := ⟨A,0,ha⟩
  have h (x : Point) : l ⬝ᵥ S.act x = r*x 2 := by
    have hl' : l = r • (Aᵀ 2) := funext he
    have hh : Aᵀ *ᵥ A *ᵥ x = x := by
      rw [mulVec_mulVec,show Aᵀ * A = 1 from mul_eq_one_comm.mp ha,one_mulVec]
    rw [hl',smul_dotProduct,smul_eq_mul]
    simp only [S,Motion.act,add_zero]
    exact congrArg (r*·) (congrFun hh 2)
  refine ⟨S.comp (cycle.comp cycle),r,hr,fun p => ?_⟩
  rw [Motion.comp_act,h,Motion.comp_act,cycle_act,cycle_act]
  rfl

theorem affine {f g : Form} (hf : f.A = 0) (h : Test f.value g.value) :
    Listed f.value g.value := by
  have hl : f.l ≠ 0 := by
    intro he
    obtain ⟨B,hB⟩ := h
    obtain ⟨p,hp,_⟩ := hB.varies
    apply hB.submersion p hp
    simp [Form.grad,Form.U,hf,he]
  obtain ⟨R,r,hr,he⟩ := align f.l hl
  obtain ⟨a,b,c,d,e,k,u,v,w,hm⟩ := f.coord g R
  have hn : Move (f.moved R).value (poly a b c d e k u v w)
      (P.first false) (poly a b c d e k u v w) := by
    refine .target (1/(2*r)) 0 (-f.c/(2*r)) 0 1 0
      (by simp [hr.ne']) (fun p => ?_) (by simp)
    rw [Form.moved_value]
    simp [P.first,P.axis,Form.value,hf,he]
    field_simp
    ring
  exact (hm.trans hn).back (one_axis ((hm.trans hn).test f.smooth g.smooth h))

lemma affine_left {a b c d e f j l m u v w : ℝ}
    (h : Test (poly 0 0 0 0 0 0 j l m) (poly a b c d e f u v w)) :
    Listed (poly 0 0 0 0 0 0 j l m) (poly a b c d e f u v w) := by
  rw [← form_poly,← form_poly] at h ⊢
  exact affine (by ext i k; fin_cases i <;> fin_cases k <;> rfl) h

theorem rank_one {m n b c d e f u v w : ℝ} (h : PairTest 0 m n b c d e f u v w) :
    Listed (X 0 m n) (Y b c d e f u v w) := by
  obtain ⟨r,s,hr,B,C,E,F,V,W,he⟩ := transverse 0 b c d e f u v w
  have hm : Move (X 0 m n) (Y b c d e f u v w)
      (X 0 (m*r+n*s) (n*r-m*s)) (Y B C 0 E F u V W) := by
    refine .source (turn r s hr 0) (fun p => ?_) he
    simp [turn_act,X]
    ring
  exact hm.back (PairTest.rank_one (hm.test x_smooth poly_smooth h))

end Quadratic.Axis
end Heat.Flows
