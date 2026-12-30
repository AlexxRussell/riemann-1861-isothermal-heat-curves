module

public import Heat.Flows.LineIdentity
public import Heat.Flows.NineHeat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Rigid changes of spatial variables. The norm on the product
space need not be Euclidean, so orthogonality is expressed by the
ordinary scalar product and balls by their defining quadratic inequality. -/

namespace Quadratic

structure Motion where
  O : Mat
  t : Point
  orth : O * Oᵀ = 1

namespace Motion
variable (R S : Motion) {B : Set Point} {f g : Scalar}

def act (x : Point) : Point := R.O *ᵥ x + R.t
def shift (v : Point) : Motion := ⟨1,v,by simp⟩
def rev : Motion := ⟨R.Oᵀ,-(R.Oᵀ *ᵥ R.t),by
  rw [transpose_transpose]
  exact mul_eq_one_comm.mp R.orth⟩
def comp : Motion := ⟨R.O*S.O,R.O *ᵥ S.t + R.t,by
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc S.O,S.orth,Matrix.one_mul,R.orth]⟩

lemma shift_act (v x : Point) : (shift v).act x = x+v := by simp [act,shift]
lemma rev_act (x : Point) : R.rev.act (R.act x) = x := by
  simp only [rev,act,mulVec_add,mulVec_mulVec,mul_eq_one_comm.mp R.orth,one_mulVec]
  abel

lemma act_rev (x : Point) : R.act (R.rev.act x) = x := by
  simp only [rev,act,mulVec_add,mulVec_neg,mulVec_mulVec,R.orth,one_mulVec]
  abel

lemma comp_act (x : Point) : (R.comp S).act x = R.act (S.act x) := by
  simp only [act,comp,mulVec_add,mulVec_mulVec,add_assoc]

lemma smooth {n : WithTop ℕ∞} : ContDiff ℝ n R.act :=
  (Vec.smooth_mul R.O contDiff_id).add contDiff_const

lemma cont : Continuous R.act := (R.smooth (n := 0)).continuous

lemma image (B : Set Point) : R.act '' (R.act ⁻¹' B) = B :=
  image_preimage_eq _ (fun x => ⟨R.rev.act x,R.act_rev x⟩)

lemma convex (hb : Convex ℝ B) : Convex ℝ (R.act ⁻¹' B) := by
  intro x hx y hy a b ha hb' he
  have hh := hb (show R.act x ∈ B from hx) (show R.act y ∈ B from hy) ha hb' he
  have hj : R.act (a • x+b • y) = a • R.act x+b • R.act y := by
    simp only [act,mulVec_add,mulVec_smul,smul_add]
    have ht : a • R.t + b • R.t = R.t := by rw [← add_smul,he,one_smul]
    rw [add_add_add_comm,ht]
  exact show R.act (a • x+b • y) ∈ B from hj.symm ▸ hh

lemma scalar (x y : Point) : (R.Oᵀ *ᵥ x) ⬝ᵥ (R.Oᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_transpose_mulVec,mulVec_mulVec,R.orth,one_mulVec,dotProduct_comm]


lemma grad (hf : ContDiff ℝ 2 f) (x : Point) :
    gradient (f ∘ R.act) x = R.Oᵀ *ᵥ gradient f (R.act x) := by
  funext i
  apply coordinate_of_deriv
  have h₁ := ((Vec.mul R.O (hasDerivAt_update x i (x i))).add_const R.t)
  have h₂ := (hf.differentiable (by decide) (R.act (Function.update x i (x i)))).hasFDerivAt
  apply (h₂.comp_hasDerivAt (x i) h₁).congr_deriv
  rw [Function.update_eq_self,derivative_dot (hf.differentiable (by decide) _),
    ←dotProduct_transpose_mulVec,single_one_dotProduct]

lemma gram_eq (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    gram (f ∘ R.act) (g ∘ R.act) = gram f g ∘ R.act := by
  funext x
  simp only [gram,Function.comp_apply,R.grad hf,R.grad hg,R.scalar]

lemma regular_iff (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Point) :
    regular (f ∘ R.act) (g ∘ R.act) x ↔ regular f g (R.act x) := by
  unfold regular
  rw [R.grad hf,R.grad hg,ne_eq,ne_eq,← dotProduct_self_eq_zero,
    ← dotProduct_self_eq_zero (v := gradient f (R.act x) ⨯₃ gradient g (R.act x)),
    cross_dot_cross,cross_dot_cross]
  simp only [R.scalar]


lemma pull_ball (p : Point) (r : ℝ) :
    R.act ⁻¹' ball p r = ball (R.rev.act p) r := by
  ext x
  have he : x - R.rev.act p = R.Oᵀ *ᵥ (R.act x - p) := by
    simp only [rev,act,mulVec_sub,mulVec_add,mulVec_mulVec,
      mul_eq_one_comm.mp R.orth,one_mulVec]
    abel
  have hh : (x - R.rev.act p) ⬝ᵥ (x - R.rev.act p) =
      (R.act x - p) ⬝ᵥ (R.act x - p) := by rw [he,R.scalar]
  simp only [ball,mem_preimage,mem_inter_iff,mem_ofPred_eq,pow_two]
  simp only [dot₃,Pi.sub_apply] at hh
  rw [hh]

lemma arcs (U : Set Point) (x : Point) (hx : R.act x ∈ U) :
    R.act '' connectedComponentIn (R.act ⁻¹' U) x = connectedComponentIn U (R.act x) := by
  have hs := R.cont.continuousOn.image_connectedComponentIn_subset
    (show x ∈ R.act ⁻¹' U from hx)
  rw [R.image] at hs
  apply Subset.antisymm hs
  have ht := R.rev.cont.continuousOn.image_connectedComponentIn_subset hx
  rw [R.rev_act] at ht
  have hsub : R.rev.act '' U ⊆ R.act ⁻¹' U := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [mem_preimage,R.act_rev]
  intro y hy
  exact ⟨R.rev.act y,connectedComponentIn_mono _ hsub (ht (mem_image_of_mem _ hy)),
    R.act_rev y⟩

lemma ranks (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Point)
    (hx : R.act x ∈ B) :
    arcRank (f ∘ R.act) (g ∘ R.act) (R.act ⁻¹' B) x = arcRank f g B (R.act x) ∧
    globalRank (f ∘ R.act) (g ∘ R.act) (R.act ⁻¹' B) x = globalRank f g B (R.act x) := by
  have he : fibre (f ∘ R.act) (g ∘ R.act) (R.act ⁻¹' B) x =
      R.act ⁻¹' fibre f g B (R.act x) := rfl
  unfold arcRank globalRank rankOn
  rw [R.gram_eq hf hg,he]
  have him (s : Set Point) : (gram f g ∘ R.act) '' s = gram f g '' (R.act '' s) :=
    (image_image (gram f g) R.act s).symm
  rw [him,him (R.act ⁻¹' _),R.arcs _ _ (self_mem_fibre hx _ _),R.image]
  exact ⟨rfl,rfl⟩

lemma test (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (h : Test f g) :
    Test (f ∘ R.act) (g ∘ R.act) := by
  obtain ⟨B,h⟩ := h
  refine ⟨R.act ⁻¹' B,h.opened.preimage R.cont,R.convex h.convex,fun x hx =>
    (R.regular_iff hf hg x).mpr (h.submersion _ hx),fun x hx => ?_,?_⟩
  · rw [(R.ranks hf hg x (B := B) hx).1]
    exact h.small _ hx
  obtain ⟨x,hx,y,hy,hgxy⟩ := h.varies
  refine ⟨R.rev.act x,by rwa [mem_preimage,R.act_rev],R.rev.act y,?_,?_⟩
  · change R.act (R.rev.act y) ∈ fibre f g B (R.act (R.rev.act x))
    rwa [R.act_rev,R.act_rev]
  · rwa [R.gram_eq hf hg,Function.comp_apply,Function.comp_apply,R.act_rev,R.act_rev]

end Motion
end Quadratic
end Heat.Flows
