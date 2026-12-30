module

public import Heat.Helmholtz.Parallel

@[expose] public section

/-! Euclidean Killing rigidity on a connected domain, with no assumption
that a fixed pair of the three modes is everywhere independent. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b c f : Scalar} {B : Set Point} {x d w : Point} {μ₁ μ₂ μ₃ : ℝ}

lemma Kills.of_near (hc : IsPreconnected B) (hx : x ∈ B) (hf : AnalyticOnNhd ℝ f B)
    (h : ∀ᶠ y in 𝓝 x, motion d w y ⬝ᵥ gradient f y = 0) : Kills B d w f := by
  have ha : AnalyticOnNhd ℝ (fun y => motion d w y ⬝ᵥ gradient f y) B :=
    fun y hy => anaDot (anaMotion d w y) (anaGrad (hf y hy))
  exact fun _ hy => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hy

/-- One motion works simultaneously for every analytic first integral
of the germ. For applications to heat flows, the germ need only be a
single regular snapshot chart. -/
theorem BasicPair.global_motion (h : BasicPair a b x) (hc : IsPreconnected B) (hx : x ∈ B) :
    ∃ d w : Point, (d ≠ 0 ∨ w ≠ 0) ∧
      ∀ f : Scalar, AnalyticOnNhd ℝ f B → (∀ᶠ y in 𝓝 x, Z a b f y = 0) → Kills B d w f := by
  obtain ⟨d,w,hn,hh⟩ := h.motion_near
  refine ⟨d,w,hn,fun f hf hz => Kills.of_near hc hx hf ?_⟩
  filter_upwards [hh,hz,(hf x hx).eventually_analyticAt] with y hy hy' hf'
  obtain ⟨r,hr,he⟩ := hy
  rw [Z_scalar _ _ hf'.differentiableAt,he,dotProduct_smul,smul_eq_mul,
    dotProduct_comm] at hy'
  exact (mul_eq_zero.mp hy').resolve_left hr

lemma eigen_Z_lap (ho : IsOpen B) (hx : x ∈ B) (hf : EigenOn B f μ₁)
    (hz : Z a b f x = 0) : Z a b (laplacian f) x = 0 := by
  have he : laplacian f =ᶠ[𝓝 x] fun y => μ₁ * f y := (ho.eventually_mem hx).mono hf.2
  change D (tangent a b x) (laplacian f) x = 0
  change D (tangent a b x) f x = 0 at hz
  rw [D_congr _ he,D_mul _ (a := fun _ => μ₁) analyticAt_const
    (Reg.eigen_analytic ho hf x hx), D_const,hz,zero_mul,mul_zero,zero_add]

lemma Z_left (b : Scalar) (ha : AnalyticAt ℝ a x) : Z a b a x = 0 := by
  rw [Z_scalar _ _ ha.differentiableAt,tangent,dot_self_cross]

lemma Z_right (a : Scalar) (hb : AnalyticAt ℝ b x) : Z a b b x = 0 := by
  rw [Z_scalar _ _ hb.differentiableAt,tangent,dot_cross_self]

theorem basic_pair_of_one (ha : EigenOn B a μ₁) (hb : EigenOn B b μ₂) (ho : IsOpen B)
    (hx : x ∈ B) (hr : regular a b x) (hm : pairRank B a b = 1) : BasicPair a b x := by
  have h₁ := Reg.eigen_analytic ho ha
  have h₂ := Reg.eigen_analytic ho hb
  refine ⟨h₁ x hx,h₂ x hx,hr,?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy
  exact ⟨pair_one_iff.mp hm _ hy,eigen_Z_lap ho hy ha (Z_left b (h₁ y hy)),
    eigen_Z_lap ho hy hb (Z_right a (h₂ y hy))⟩

lemma symmetry_at (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hr : regular a b x) (hm : genericRank B a b c = 1) : Symmetry B a b c := by
  have hp := basic_pair_of_one h.first h.second ho hx hr
    ((active_rank h ho hc ⟨x,hx,hr⟩).trans hm)
  obtain ⟨d,w,hn,hh⟩ := hp.global_motion hc hx
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hf := Reg.eigen_analytic ho h.third
  refine ⟨d,w,hn,hh a ha (hp.near.mono fun _ hy => Z_left b hy.left),
    hh b hb (hp.near.mono fun _ hy => Z_right a hy.right),hh c hf ?_⟩
  filter_upwards [hp.near,ho.mem_nhds hx] with y hy hy'
  exact Z_third (hf y hy') (h.rank y hy') hy.reg

lemma symmetry_rotate (h : Symmetry B b c a) : Symmetry B a b c := by
  obtain ⟨d,w,hn,hb,hc,ha⟩ := h
  exact ⟨d,w,hn,ha,hb,hc⟩

theorem symmetry_iff_one (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : B.Nonempty) : Symmetry B a b c ↔ genericRank B a b c = 1 := by
  refine ⟨fun hs => hs.rank_one h ho,fun hm => ?_⟩
  obtain ⟨p,hp⟩ := hn
  rcases one_regular (h.rank p hp) with hr|hr|hr
  · exact symmetry_at h ho hc hp hr hm
  · exact symmetry_rotate (symmetry_at (rotateTriple h) ho hc hp hr
      ((rank_rotate B a b c).symm.trans hm))
  exact symmetry_rotate (symmetry_rotate
    (symmetry_at (rotateTriple (rotateTriple h)) ho hc hp hr
      ((rank_rotate B b c a).symm.trans ((rank_rotate B a b c).symm.trans hm))))

theorem nonvanishing_iff_one (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : B.Nonempty) :
    (∃ d w : Point, (∀ x ∈ B, motion d w x ≠ 0) ∧
      Kills B d w a ∧ Kills B d w b ∧ Kills B d w c) ↔ genericRank B a b c = 1 := by
  rw [← symmetry_iff_one h ho hc hn]
  constructor
  · rintro ⟨d,w,hne,ha,hb,hc'⟩
    obtain ⟨p,hp⟩ := hn
    refine ⟨d,w,?_,ha,hb,hc'⟩
    by_contra! hh
    exact hne _ hp (by simp [motion,hh.1,hh.2])
  rintro ⟨d,w,hne,ha,hb,hc'⟩
  exact ⟨d,w,Kills.no_zero h ho hne ha hb hc',ha,hb,hc'⟩

end Heat.Helmholtz
