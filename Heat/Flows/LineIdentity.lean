module

public import Heat.Flows.FormJet

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! From the arc rank bound to a polynomial identity on all of space.
The same local implicit-function argument works with either convention
for the rank. The centre of the ball need not be the origin. -/

namespace Quadratic

/-- The necessary conditions common to both rank conventions. -/
structure TestOn (f g : Scalar) (B : Set Point) : Prop where
  opened : IsOpen B
  convex : Convex ℝ B
  submersion : ∀ x ∈ B, regular f g x
  small : ∀ x ∈ B, arcRank f g B x ≤ 2
  varies : ∃ x ∈ B, ∃ y ∈ fibre f g B x, gram f g y ≠ gram f g x

def Test (f g : Scalar) : Prop := ∃ B, TestOn f g B

theorem test_of_ranks {B : Set Point} {f g : Scalar} (ho : IsOpen B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (hr : ∀ x ∈ B, regular f g x)
    (hm : ∀ x ∈ B, arcRank f g B x = 2 ∨ globalRank f g B x = 2) :
    Test f g := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨B,ho,hc,hr,fun y hy => ?_,x,hx,?_⟩
  · exact (hm y hy).elim (fun h => h.le) (fun h => (arcRank_le_globalRank _ _ _ _).trans h.le)
  by_contra! h
  have h₁ : globalRank f g B x = 1 :=
    rankOn_one (fun y hy z hz => (h y hy).trans (h z hz).symm)
  have := arcRank_le_globalRank f g B x
  have := hm x hx
  omega

namespace Form

variable {f g : Form} {x : Point} {B : Set Point}

abbrev arc (f g : Form) (B : Set Point) (x : Point) :=
  connectedComponentIn (fibre f.value g.value B x) x

lemma arc_same {y : Point} (hy : y ∈ arc f g B x) : arc f g B x = arc f g B y := by
  have h : fibre f.value g.value B y = fibre f.value g.value B x := by
    have h' := connectedComponentIn_subset _ _ hy
    unfold fibre
    rw [h'.2.1,h'.2.2]
  exact (connectedComponentIn_eq hy).trans (by unfold arc; rw [h])

lemma annihilate {c : Scalar} (ho : IsOpen B) (hx : x ∈ B)
    (hc : ContDiff ℝ 2 c) (he : ∀ y ∈ arc f g B x, c y = c x) :
    gradient c x ⬝ᵥ tangent f g x = 0 := by
  have hh : gradient c x ⬝ᵥ (gradient f.value x ⨯₃ gradient g.value x) = 0 := by
    by_contra h
    obtain ⟨γ,_,_,hm⟩ := local_parameter ho hx f.smooth.contDiffAt g.smooth.contDiffAt
      hc.contDiffAt h
    obtain ⟨l,r,hlr,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
    obtain ⟨t,ht,ht'⟩ := exists_between hlr.2
    have h' := hh (show t ∈ Ioo l r from ⟨hlr.1.trans ht,ht'⟩)
    exact ht.ne ((he _ h'.1).symm.trans h'.2)
  rw [tangent_eq,dotProduct_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)


lemma along {F : Point → Point} {w : Point}
    (ho : IsOpen B) (hx : x ∈ B) (hf : ContDiff ℝ 2 F)
    (hd : ∀ γ : ℝ → Point, HasDerivAt γ (tangent f g (γ 0)) 0 → γ 0 = x →
      HasDerivAt (F ∘ γ) w 0)
    (v : Point) (hb : ∀ y ∈ arc f g B x, v ⬝ᵥ F y = v ⬝ᵥ F x) :
    v ⬝ᵥ w = 0 := by
  let c := fun y => v ⬝ᵥ F y
  have hc : ContDiff ℝ 2 c := Vec.smooth_dot contDiff_const hf
  have hz := annihilate (c := c) ho hx hc hb
  let γ : ℝ → Point := fun t => x + t • tangent f g x
  have he : γ 0 = x := by simp [γ]
  have h : HasDerivAt γ (tangent f g (γ 0)) 0 := by
    rw [he]
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent f g x)).const_add x)
  have hd₁ : HasDerivAt (c ∘ γ) (v ⬝ᵥ w) 0 := by
    have h' := Vec.dot (hasDerivAt_const (0:ℝ) v) (hd γ h he)
    rw [zero_dotProduct,zero_add] at h'
    exact h'
  have hd₂ := (hc.differentiable (by decide) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 h
  rw [derivative_dot (hc.differentiable (by decide) _),he,hz] at hd₂
  exact hd₁.unique hd₂

theorem wedge_at (ho : IsOpen B) (hx : x ∈ B) (hr : arcRank f.value g.value B x ≤ 2) :
    W f g x = 0 := by
  apply scaleCross (u := D f g x) (v := DD f g x)
  by_contra h
  have hr' : 3 ≤ arcRank f.value g.value B x := by
    apply three_le_of_normals (mem_connectedComponentIn (self_mem_fibre hx _ _)) h
    intro v hv
    have hz (y) (hy : y ∈ arc f g B x) : v ⬝ᵥ scaleGram (D f g y) = 0 := by
      refine along (f := f) (g := g) ho (connectedComponentIn_subset _ _ hy).1
        (gram_smooth f g) (fun γ hd he => ?_) v ?_
      · rw [← he]
        exact derivativeG f g hd
      · rw [← arc_same hy]
        exact fun w hw => (hv _ hw).trans (hv _ hy).symm
    have hm := hz x (mem_connectedComponentIn (self_mem_fibre hx _ _))
    refine ⟨hm,along (f := f) (g := g) (F := scaleGram ∘ D f g) ho hx ?_ ?_ v
      (fun y hy => (hz _ hy).trans hm.symm)⟩
    · have hd := contDiff_pi.mp (smoothD (n := 2) f g)
      exact Vec.smooth_triple (contDiff_const.mul (hd 0)) (contDiff_const.mul (hd 1))
        (contDiff_const.mul (hd 2))
    · intro γ hd he
      rw [← he]
      exact scaleDerivative (derivativeD f g hd)
  omega

theorem line_identity (h : Test f.value g.value) (x : Point) :
    wedge f.A g.A (f.U x) (g.U x) = 0 := by
  obtain ⟨B,h⟩ := h
  obtain ⟨y,hy,_⟩ := h.varies
  have he : W f g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [h.opened.mem_nhds hy] with z hz
    exact wedge_at h.opened hz (h.small z hz)
  exact congrFun ((smoothW f g).analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const he) x

end Form
end Quadratic
end Heat.Flows
