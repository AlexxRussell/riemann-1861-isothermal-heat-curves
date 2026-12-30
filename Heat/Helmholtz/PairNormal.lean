module

public import Heat.Helmholtz.Profiles

@[expose] public section

/-! A global normal form with an unrestricted transverse third eigenmode.
The two profiles may have critical points, but never at a common argument. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {B : Set Point} {a b c t : Scalar} {A : Support} {x p : Point}
  {z μ₁ μ₂ μ₃ r s : ℝ} {F G : ℝ → ℝ}

lemma rank_of_profile (ha : gradient a x = r • gradient t x)
    (hb : gradient b x = s • gradient t x) :
    planeRank a b c x ↔ (r ≠ 0 ∨ s ≠ 0) ∧ regular t c x := by
  constructor
  · intro hr
    constructor
    · by_contra! hz
      rw [hz.1,zero_smul] at ha
      rw [hz.2,zero_smul] at hb
      exact no_shared_critical hr ha hb
    intro htc
    have hct : gradient c x ⨯₃ gradient t x = 0 := by rw [← cross_anticomm,htc,neg_zero]
    have hh := one_regular hr
    simp [regular,ha,hb,htc,hct] at hh
  rintro ⟨hn,hr⟩
  by_cases h : r = 0
  · have hs := hn.resolve_left (not_not.mpr h)
    have hbc : regular b c x := by
      unfold regular
      rw [hb,map_smul,LinearMap.smul_apply]
      exact smul_ne_zero hs hr
    unfold planeRank
    rw [Set.insert_comm (gradient a x),Set.pair_comm (gradient a x)]
    exact plane_of_regular (c := a) (r := 0) (s := 0) hbc (by simp [ha,h])
  have hac : regular a c x := by
    unfold regular
    rw [ha,map_smul,LinearMap.smul_apply]
    exact smul_ne_zero h hr
  unfold planeRank
  rw [Set.pair_comm (gradient b x)]
  exact plane_of_regular (c := b) (r := s/r) (s := 0) hac
    (by rw [ha,hb,zero_smul,add_zero,smul_smul,div_mul_cancel₀ _ h])

structure PairNormal (B : Set Point) (a b c : Scalar) (μ₁ μ₂ μ₃ : ℝ)
    (A : Support) (z : ℝ) (F G : ℝ → ℝ) : Prop where
  label : DistanceLabel B A z
  first : RadialProfile B a μ₁ A z F
  second : RadialProfile B b μ₂ A z G
  third : EigenOn B c μ₃
  critical : ∀ r ∈ A.dist z '' B, deriv F r ≠ 0 ∨ deriv G r ≠ 0
  transverse : ∀ x ∈ B, regular (A.dist z) c x

lemma alignment_normal (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hp : p ∈ B) (hg : Alignment B a b A)
    (hb : MapsTo (A.retract z p) B B) :
    PairNormal B a b c μ₁ μ₂ μ₃ A z (a ∘ A.sectionAt z p) (b ∘ A.sectionAt z p) := by
  have ht : DistanceLabel B A z := ⟨hg.valid,hg.regular⟩
  have hf := ht.profile ho hc hp hb h.first hg.left
  have hg' := ht.profile ho hc hp hb h.second hg.right
  have he (x) (hx : x ∈ B) := (rank_of_profile (c := c) (ht.gradient_formula ho hx hf)
    (ht.gradient_formula ho hx hg')).mp (h.rank x hx)
  refine ⟨ht,hf,hg',h.third,?_,fun x hx => (he x hx).2⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (he x hx).1

theorem PairNormal.triple (h : PairNormal B a b c μ₁ μ₂ μ₃ A z F G)
    (ho : IsOpen B) (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃) :
    Triple B a b c μ₁ μ₂ μ₃ ∧ ¬ Active B a b := by
  refine ⟨⟨hd,h.label.eigen ho h.first,h.label.eigen ho h.second,h.third,?_⟩,?_⟩
  · intro x hx
    apply (rank_of_profile (h.label.gradient_formula ho hx h.first)
      (h.label.gradient_formula ho hx h.second)).mpr
    exact ⟨h.critical _ (mem_image_of_mem _ hx),h.transverse x hx⟩
  rintro ⟨x,hx,hr⟩
  exact hr (by simp [h.label.gradient_formula ho hx h.first,h.label.gradient_formula ho hx h.second])

lemma Support.positive_shift {R : ℝ} (hv : A.Valid)
    (hn : ∀ x ∈ ball p R, A.field x ≠ 0) :
    ∃ z : ℝ, ∀ x ∈ ball p R, 0 < A.dist z x := by
  cases A with
  | plane d =>
    refine ⟨R - d ⬝ᵥ p,fun x hx => ?_⟩
    have he := Support.lipschitz (A := .plane d) hv 0 x p
    obtain ⟨hr,hh⟩ := in_ball.mp hx
    simp only [dist,add_zero] at he ⊢
    nlinarith
  | radial o d => exact ⟨0,fun _ hx => radial_pos (hn _ hx) 0⟩

theorem dependent_ball_iff {R : ℝ} (hr : 0 < R)
    (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃) (hv : Varying (ball p R) a b c) :
    Triple (ball p R) a b c μ₁ μ₂ μ₃ ∧ ¬ Active (ball p R) a b ↔
      ∃ A z F G, PairNormal (ball p R) a b c μ₁ μ₂ μ₃ A z F G ∧
        ∀ x ∈ ball p R, 0 < A.dist z x := by
  have ho := open_ball p R
  have hc := preconnected_ball p R
  have hp := mem_ball (p := p) hr
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨A,hA⟩ := global_alignment h ho hc ⟨p,hp⟩ hv hh
    obtain ⟨z,hz⟩ := Support.positive_shift hA.valid hA.regular
    have he : MapsTo (A.retract z p) (ball p R) (ball p R) :=
      fun _ hx => Support.retract_in_ball hA.valid z (hA.regular p hp) hx
    exact ⟨A,z,_,_,alignment_normal h ho hc hp hA he,hz⟩
  rintro ⟨_,_,_,_,h,_⟩
  exact h.triple ho hd

theorem dependent_univ_iff (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃)
    (hv : Varying univ a b c) :
    Triple univ a b c μ₁ μ₂ μ₃ ∧ ¬ Active univ a b ↔
      ∃ d F G, PairNormal univ a b c μ₁ μ₂ μ₃ (.plane d) 0 F G := by
  have hc : IsPreconnected (univ : Set Point) := (show Convex ℝ (univ : Set Point) from convex_univ).isPreconnected
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨A,hA⟩ := global_alignment h isOpen_univ hc univ_nonempty hv hh
    cases A with
    | plane d =>
      have he : MapsTo ((Support.plane d).retract 0 0) univ univ := fun _ _ => mem_univ _
      exact ⟨d,_,_,alignment_normal h isOpen_univ hc (mem_univ 0) hA he⟩
    | radial o d => exact (hA.regular o (mem_univ _) (by simp [Support.field,proj])).elim
  rintro ⟨_,_,_,h⟩
  exact h.triple isOpen_univ hd

end Heat.Helmholtz
