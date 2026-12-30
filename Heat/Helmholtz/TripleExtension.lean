module

public import Heat.Helmholtz.RankTest

@[expose] public section

/-! Global continuation of a germ of a rank-two eigenfunction triple.
Real Taylor growth controls the three modes individually. Analytic
continuation handles the determinant and leaves one strict inequality. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {p : Point} {U B : Set Point} {μ μ₁ μ₂ μ₃ R : ℝ}
variable {P Q T : Jets} {f g a b c : Scalar} {H : Jets → Prop}

def Matches (p : Point) (a b c A B C : Scalar) : Prop :=
  A =ᶠ[𝓝 p] a ∧ B =ᶠ[𝓝 p] b ∧ C =ᶠ[𝓝 p] c

def Test (B : Set Point) (p : Point) (H : Jets → Prop) (P Q T : Jets) : Prop :=
  H P ∧ H Q ∧ H T ∧
    ∀ x ∈ B, 0 < minors (extension p P) (extension p Q) (extension p T) x

structure ExtensionLaw (B : Set Point) (p : Point) (H : Jets → Prop) : Prop where
  ho : IsOpen B
  hc : IsPreconnected B
  hp : p ∈ B
  bound : ∀ {f μ P}, EigenOn B f μ → HasFPowerSeriesAt f P p → H P
  realize : ∀ {f μ P}, HasFPowerSeriesAt f P p → H P →
    (∀ᶠ y in 𝓝 p, laplacian f y = μ * f y) → EigenOn B (extension p P) μ

lemma ball_law (hR : 0 < R) : ExtensionLaw (ball p R) p (fun S => Growth S R) :=
  ⟨open_ball _ _,preconnected_ball _ _,mem_ball hR,necessary,
    fun hP h he => (sufficient hP h he).1⟩

lemma univ_law : ExtensionLaw univ p EntireGrowth :=
  ⟨isOpen_univ,(convex_univ : Convex ℝ (univ : Set Point)).isPreconnected,mem_univ _,
    fun hf hP R hR => necessary ((all_radii (p:=p)).mp hf R hR) hP,
    fun hP h he => (all_radii (p:=p)).mpr fun R hR => (sufficient hP (h R hR) he).1⟩

lemma ExtensionLaw.unique (L : ExtensionLaw B p H) (hf : HasFPowerSeriesAt f P p)
    (hg : EigenOn B g μ) (hm : g =ᶠ[𝓝 p] f) :
    H P ∧ ∀ x ∈ B, g =ᶠ[𝓝 x] extension p P := by
  have hP := hf.congr hm.symm
  have h := L.bound hg hP
  have he := L.realize hP h (lap_germ L.ho L.hp hg)
  have hu := analytic_unique L.ho L.hc L.hp hg he (extension_germ hP).symm
  exact ⟨h,fun _ hx => (L.ho.eventually_mem hx).mono fun _ hy => hu hy⟩

lemma analytic_det (ho : IsOpen B) (ha : EigenOn B a μ₁) (hb : EigenOn B b μ₂)
    (hc : EigenOn B c μ₃) : AnalyticOnNhd ℝ (tripleDet a b c) B :=
  fun x hx => anaDot (anaGrad (Reg.eigen_analytic ho hc x hx))
    (anaCross (anaGrad (Reg.eigen_analytic ho ha x hx)) (anaGrad (Reg.eigen_analytic ho hb x hx)))

theorem ExtensionLaw.triple_iff (L : ExtensionLaw B p H) (ho : IsOpen U) (hp : p ∈ U)
    (h : Triple U a b c μ₁ μ₂ μ₃)
    (ha : HasFPowerSeriesAt a P p) (hb : HasFPowerSeriesAt b Q p) (hc : HasFPowerSeriesAt c T p) :
    (∃ A B' C, Triple B A B' C μ₁ μ₂ μ₃ ∧ Matches p a b c A B' C) ↔ Test B p H P Q T := by
  constructor
  · rintro ⟨A,B',C,e,ma,mb,mc⟩
    obtain ⟨pa,ea⟩ := L.unique ha e.first ma
    obtain ⟨pb,eb⟩ := L.unique hb e.second mb
    obtain ⟨pc,ec⟩ := L.unique hc e.third mc
    refine ⟨pa,pb,pc,fun x hx => ?_⟩
    exact (plane_iff.mp ((plane_congr (ea x hx) (eb x hx) (ec x hx)).mp (e.rank x hx))).2
  rintro ⟨pa,pb,pc,hm⟩
  have ea := L.realize ha pa (lap_germ ho hp h.first)
  have eb := L.realize hb pb (lap_germ ho hp h.second)
  have ec := L.realize hc pc (lap_germ ho hp h.third)
  have ma := extension_germ ha
  have mb := extension_germ hb
  have mc := extension_germ hc
  refine ⟨_,_,_,⟨h.distinct,ea,eb,ec,?_⟩,ma,mb,mc⟩
  have hz : tripleDet (extension p P) (extension p Q) (extension p T) =ᶠ[𝓝 p] 0 := by
    filter_upwards [ho.eventually_mem hp,eventually_eventually_nhds.mpr ma,
      eventually_eventually_nhds.mpr mb,eventually_eventually_nhds.mpr mc] with x hx m₁ m₂ m₃
    exact det_zero ((plane_congr m₁ m₂ m₃).mpr (h.rank x hx))
  intro x hx
  exact plane_iff.mpr ⟨(analytic_det L.ho ea eb ec).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    L.hc L.hp hz hx,hm x hx⟩

end Heat.Helmholtz.Taylor
