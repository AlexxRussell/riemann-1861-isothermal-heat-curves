module

public import Heat.Helmholtz.PairNormal
public import Heat.Flows.LowRanks
public import Heat.Flows.Cubic

@[expose] public section

/-! Each of the five classes is inhabited. The ranks refer to the same
intrinsic generic rank used in the classification. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b c : Scalar} {μ₁ μ₂ μ₃ R : ℝ} {p : Point} {B : Set Point}

lemma varies_at (ho : IsOpen B) (hp : p ∈ B) (hn : gradient a p ≠ 0) : ¬ Constant B a := by
  rintro ⟨k,hk⟩
  apply hn
  have he : a =ᶠ[𝓝 p] fun _ => k := (ho.eventually_mem hp).mono hk
  rw [grad_congr he]
  funext i
  simp [gradient,coordinate]

lemma regular_varies (ho : IsOpen B) (hp : p ∈ B) (hr : regular a b p) : ¬ Constant B a :=
  varies_at ho hp (by intro h; exact hr (by simp [h]))

lemma independent_at (ho : IsOpen B) (hp : p ∈ B) (ha : regular a b p)
    (hb : regular b c p) (hc : regular c a p) :
    Varying B a b c ∧ IndependentPairs B a b c :=
  ⟨⟨regular_varies ho hp ha,regular_varies ho hp hb,regular_varies ho hp hc⟩,
    ⟨p,hp,ha⟩,⟨p,hp,hb⟩,⟨p,hp,hc⟩⟩

lemma fixed_rank (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : Active B a b) {n : ℕ} (he : ∀ x ∈ B, arcRank a b B x = n) :
    genericRank B a b c = n := by
  have hn : B.Nonempty := by obtain ⟨x,hx,_⟩ := ha; exact ⟨x,hx⟩
  obtain ⟨x,hx,hh⟩ := (generic_computes h ho hc).witness hn
  exact (hh ha).2.symm.trans (he x hx)

def Realized (i : Class) (n : ℕ) : Prop :=
  ∃ (p : Point) (R : ℝ) (a b c : Scalar) (μ₁ μ₂ μ₃ : ℝ), 0 < R ∧
    Triple (ball p R) a b c μ₁ μ₂ μ₃ ∧ Belongs (ball p R) a b c i ∧
    genericRank (ball p R) a b c = n

lemma realizes_constant : Realized .constant 4 := by
  have hp : (0:Point) ∈ ball 0 1 := mem_ball one_pos
  have h := Full.class_one (ball 0 1)
  refine ⟨0,1,_,_,_,_,_,_,one_pos,h,Or.inr (Or.inr ⟨1,fun _ _ => rfl⟩),?_⟩
  exact fixed_rank h (open_ball _ _) (preconnected_ball _ _) ⟨0,hp,Full.submersion _⟩
    (fun _ hx => Full.arc_four (open_ball _ _) hx)

open Flows.Parallel in
lemma realizes_dependent : Realized .dependent 1 := by
    have hp : (0:Point) ∈ ball 0 1 := mem_ball one_pos
    have ho := open_ball 0 1
    have h := class_two (ball 0 1)
    have hv : Varying (ball 0 1) height exponential transverse := by
      refine ⟨regular_varies ho hp (submersion 0),varies_at ho hp ?_,
        regular_varies ho hp (regular_swap (submersion 0))⟩
      intro hz
      have he := congrFun hz 2
      simp [de.grad,exponential] at he
    have hd : ¬ IndependentPairs (ball 0 1) height exponential transverse := by
      rintro ⟨⟨x,_,hx⟩,_⟩
      exact hx (fixed_direction x)
    refine ⟨0,1,_,_,_,_,_,_,one_pos,h,⟨hv,hd⟩,?_⟩
    apply Symmetry.rank_one _ h ho
    refine ⟨axis 1,0,Or.inl (by simp [axis]),?_,?_,?_⟩ <;>
      intro x _ <;> simp [motion,axis,dz.grad,de.grad,dt.grad]

lemma realizes_one : Realized .one 1 := by
  have hp : (0:Point) ∈ ball 0 1 := mem_ball one_pos
  have h := Translation.class_three (ball 0 1)
  obtain ⟨h₁,h₂,h₃⟩ := Translation.regularity 0
  obtain ⟨hv,hi⟩ := independent_at (open_ball _ _) hp h₁ h₃ (regular_swap h₂)
  have hm := fixed_rank h (open_ball _ _) (preconnected_ball _ _) hi.1
    (fun _ _ => (Translation.rank_one _ _).1)
  exact ⟨0,1,_,_,_,_,_,_,one_pos,h,⟨hv,hi,hm⟩,hm⟩

lemma realizes_two : Realized .two 2 := by
  have hp : ![1,1,0] ∈ Plane.D := mem_ball (by norm_num)
  have hx := Plane.ball_region hp
  have h₁ := Plane.submersion (show (1:ℝ) ≠ 2 by norm_num) hx
  have h₂ := Plane.submersion (show (2:ℝ) ≠ 3 by norm_num) hx
  have h₃ := Plane.submersion (show (3:ℝ) ≠ 1 by norm_num) hx
  obtain ⟨hv,hi⟩ := independent_at (open_ball _ _) hp h₁ h₂ h₃
  have hm := fixed_rank Plane.class_four (open_ball _ _) (preconnected_ball _ _) hi.1
    (fun _ hx => (Plane.rank_two hx).1)
  exact ⟨![1,1,0],1/4,_,_,_,_,_,_,by norm_num,Plane.class_four,⟨hv,hi,hm⟩,hm⟩

lemma realizes_three : Realized .three 3 := by
  let p : Point := ![0,1,0]
  have hp : p ∈ ball p 1 := mem_ball one_pos
  have h := Cubic.class_five (ball p 1)
  have h₂ : regular Cubic.B Cubic.C p := by
    intro hz
    have he := congrFun hz 0
    norm_num [Cubic.dB.grad,Cubic.dC.grad,Cubic.A,Cubic.B,Cubic.C,Cubic.T,p,cross_apply] at he
  have h₃ : regular Cubic.C Cubic.A p := by
    intro hz
    have he := congrFun hz 0
    norm_num [Cubic.dA.grad,Cubic.dC.grad,Cubic.A,Cubic.B,Cubic.C,Cubic.T,p,cross_apply] at he
  obtain ⟨hv,hi⟩ := independent_at (open_ball _ _) hp (Cubic.submersion _) h₂ h₃
  have hm := fixed_rank h (open_ball _ _) (preconnected_ball _ _) hi.1
    (fun _ hx => (Cubic.rank_three (open_ball _ _) hx).1)
  exact ⟨p,1,_,_,_,_,_,_,one_pos,h,⟨hv,hi,hm⟩,hm⟩

theorem all_classes : Realized .constant 4 ∧ Realized .dependent 1 ∧
    Realized .one 1 ∧ Realized .two 2 ∧ Realized .three 3 :=
  ⟨realizes_constant,realizes_dependent,realizes_one,realizes_two,realizes_three⟩

end Heat.Helmholtz
