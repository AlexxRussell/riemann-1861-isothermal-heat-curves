module

public import Heat.Flows.ClassicalHeat
public import Heat.Flows.GlobalQuadratic
public import Heat.Flows.LabelImage

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


open scoped ContDiff

variable {f g : Scalar} {B : Set Point} {a b : ℝ} {p : Point} {I : Set ℝ}
    {u : ℝ → Scalar}

/-- A local analytic section through any regular point. -/
theorem analytic_section (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hr : regular f g p) :
    ∃ σ : Labels → Point, σ (pair f g p) = p ∧ AnalyticAt ℝ σ (pair f g p) ∧
      ∀ᶠ q in 𝓝 (pair f g p), pair f g (σ q) = q := by
  obtain ⟨i,hi⟩ := regular_coordinate hr
  let c := fun x : Point => x i
  have hc : ContDiffAt ℝ ω c p := by unfold c; fun_prop
  obtain ⟨L,hL⟩ := triple_invertible hf.contDiffAt hg.contDiffAt (hc.of_le (by decide)) hi
  have ht : ContDiffAt ℝ ω (tripleMap f g c) p := by
    apply contDiffAt_pi.mpr
    intro j
    fin_cases j
    · exact hf.contDiffAt
    · exact hg.contDiffAt
    · exact hc
  let inv := ht.localInverse hL (by decide)
  let l := fun q => join q (c p)
  have hl : ContDiff ℝ ω l := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
    · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
    · exact contDiff_const
  have h₀ : ContDiffAt ℝ ω inv (l (pair f g p)) := ht.to_localInverse hL (by decide)
  refine ⟨inv ∘ l,ht.localInverse_apply_image hL (by decide),
    (h₀.comp _ hl.contDiffAt).analyticAt,?_⟩
  have he : ∀ᶠ x in 𝓝 (l (pair f g p)), tripleMap f g c (inv x) = x :=
    (ht.hasStrictFDerivAt hL (by decide)).eventually_right_inverse
  exact (hl.continuous.continuousAt.eventually he).mono fun _ hx => chart_pair hx

theorem analytic_profile {v : Scalar} {F : Labels → ℝ}
    (ho : IsOpen B) (hf : AnalyticOnNhd ℝ f B) (hg : AnalyticOnNhd ℝ g B)
    (hr : ∀ x ∈ B, regular f g x) (hv : AnalyticOnNhd ℝ v B)
    (he : ∀ x ∈ B, v x = F (pair f g x)) : AnalyticOnNhd ℝ F (pair f g '' B) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨σ,h₀,hσ,hq⟩ := analytic_section (hf _ hx) (hg _ hx) (hr _ hx)
  have hs : σ (pair f g x) ∈ B := h₀.symm ▸ hx
  apply ((hv _ hs).comp hσ).congr
  filter_upwards [hq,hσ.continuousAt.eventually (ho.mem_nhds hs)] with z hz hy
  exact (he _ hy).trans (congrArg F hz)

namespace Quadratic

theorem OfDegreeTwo.analytic (hf : OfDegreeTwo f a) (x : Point) : AnalyticAt ℝ f x := by
  obtain ⟨G,rfl⟩ := (degree_iff f).mp ⟨_,hf⟩
  exact (G.smooth (n := ω)).contDiffAt.analyticAt

theorem heat_profile (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b)
    (ho : IsOpen B) (hc : Convex ℝ B) (hi : IsOpen I)
    (hr : ∀ x ∈ B, regular f g x) (hu : ClassicalOn B I u)
    (he : ∀ t ∈ I, basicOnArcs f g B (u t)) :
    ∃ F : Profile, (∀ t ∈ I, AnalyticOnNhd ℝ (F t) (pair f g '' B)) ∧
      (∀ t ∈ I, ∀ p ∈ B, u t p = pull f g F t p) ∧
      (∀ t ∈ I, basicOnFibres f g B (u t)) ∧
      (∀ G : Profile, (∀ t ∈ I, ∀ p ∈ B, u t p = pull f g G t p) →
        ∀ t ∈ I, EqOn (G t) (F t) (pair f g '' B)) := by
  have ha := hu.spatial_analytic ho hi
  have hh (t) (ht : t ∈ I) := analytic_descent hf hg ho hc hr (ha t ht) (he t ht)
  choose! F _ hF using hh
  refine ⟨F,fun t ht => analytic_profile ho (fun x _ => hf.analytic x)
    (fun x _ => hg.analytic x) hr (ha t ht) (hF t ht),hF,?_,?_⟩
  · intro t ht x hx y hy hw
    rw [hF _ ht x hx,hF _ ht y hy,hw]
  rintro G hG t ht _ ⟨p,hp,rfl⟩
  exact (hG _ ht p hp).symm.trans (hF _ ht p hp)


theorem Model.classical_reduction {d : Point} {A : Labels → Point}
    (hm : Model f g a b d A) (ho : IsOpen B) (hc : Convex ℝ B) (hi : IsOpen I)
    (hr : ∀ p ∈ B, regular f g p) (hv : ∀ p ∈ B, globalRank f g B p = 2)
    (hu : ClassicalOn B I u) :
    (∀ t ∈ I, basicOnArcs f g B (u t)) ↔
      ∃ F, Equations (pair f g '' B) I a b d A F ∧
        (∀ t ∈ I, AnalyticOnNhd ℝ (F t) (pair f g '' B)) ∧
        ∀ t ∈ I, ∀ p ∈ B, u t p = pull f g F t p := by
  have hh := hm.reduction ho hc hi hr hv (hu.spatial_analytic ho hi)
  constructor
  · intro hb
    obtain ⟨F,hF,he⟩ := hh.mp ⟨hu.heat,hb⟩
    exact ⟨F,hF,fun t ht => analytic_profile ho (fun x _ => hm.first.analytic x)
      (fun x _ => hm.second.analytic x) hr (hu.spatial_analytic ho hi t ht) (he t ht),he⟩
  rintro ⟨F,hF,_,he⟩
  exact (hh.mpr ⟨F,hF,he⟩).2

/-- Global quadratic part of Question 9.2. The two conventions give
the same nine normal forms and the same heat solutions. Every solution
has a single analytic spatial profile on the whole label image. -/
theorem global_quadratic_heat (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b)
    (p : Point) {r : ℝ} (hp : 0 < r) (hr : ∀ x ∈ ball p r, regular f g x) :
    ((∀ x ∈ ball p r, arcRank f g (ball p r) x = 2) ↔ Listed f g) ∧
    ((∀ x ∈ ball p r, globalRank f g (ball p r) x = 2) ↔ Listed f g) ∧
    IsSimplyConnected (pair f g '' ball p r) ∧
    (Listed f g → ∃ v : ℝ → Scalar,
      (∀ t, basicOnFibres f g (ball p r) (v t)) ∧
      ∀ I : Set ℝ, IsOpen I → I.Nonempty → ClassicalOn (ball p r) I v ∧
        ∀ x ∈ ball p r, Spanning v I x) ∧
    (∀ I : Set ℝ, IsOpen I → ∀ v, ClassicalOn (ball p r) I v →
      ((∀ t ∈ I, basicOnArcs f g (ball p r) (v t)) ↔
        ∃ F : Profile, (∀ t ∈ I, AnalyticOnNhd ℝ (F t) (pair f g '' ball p r)) ∧
          ∀ t ∈ I, ∀ x ∈ ball p r, v t x = F t (pair f g x))) := by
  have ho := open_ball p r
  have hc := convex_physical_ball p r
  obtain ⟨h₁,h₂,h₃,_⟩ := global_quadratic hf hg p hp hr
  refine ⟨h₁,h₂,simply_connected_image ho hc ⟨p,mem_ball hp⟩ hf hg hr,?_,?_⟩
  · intro h
    obtain ⟨v,hv,hd,hb,hs⟩ := h₃ h
    exact ⟨v,hb,fun I hi hn => ⟨hv.classical hd ho hi,hs _ hi hn⟩⟩
  intro I hi v hv
  constructor
  · intro hh
    obtain ⟨F,ha,he,_⟩ := heat_profile hf hg ho hc hi hr hv hh
    exact ⟨F,ha,he⟩
  rintro ⟨F,_,he⟩ t ht
  apply on_components
  intro x hx y hy hxy
  rw [he t ht x hx,he t ht y hy,hxy]

end Quadratic
end Heat.Flows
