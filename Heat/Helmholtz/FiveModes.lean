module

public import Heat.Helmholtz.ProfileJet
public import Heat.Helmholtz.PencilRank

@[expose] public section

/-! For a fixed eigenvalue, at most four independent Helmholtz modes
can be constant on the arcs of a rank-two pair. The coefficients in
the relation are constant on the entire connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {a b : Scalar} {x : Point} {B : Set Point} {μ ν ρ : ℝ}
    {C D : Labels → Point} {W : Labels → Labels} {p : Labels}

theorem Pencil.relation (h : Pencil C D W p) (F : Fin 5 → Labels → ℝ)
    (hf : ∀ i, AnalyticAt ℝ (F i) p)
    (he : ∀ i, ∀ᶠ q in 𝓝 p, FlowEquation C D W (F i) ρ q) :
    ∃ r : Fin 5 → ℝ, (∃ i, r i ≠ 0) ∧ ∀ᶠ q in 𝓝 p, ∑ i, r i * F i q = 0 := by
  obtain ⟨r,hr,hz⟩ := Order.dependent (h.system ρ) (h.unit ρ)
    (fun i => Bivariate.atPoint (hf i)) (fun i => h.germ (hf i) (he i))
  refine ⟨r,hr,?_⟩
  have he' := (Order.coe_sum F hf r Finset.univ).symm.trans (congrArg Subtype.val hz)
  exact Germ.coe_eq.mp he'

def Relation (B : Set Point) (c : Fin 5 → Scalar) : Prop :=
  ∃ r : Fin 5 → ℝ, (∃ i, r i ≠ 0) ∧ ∀ x ∈ B, ∑ i, r i*c i x = 0

lemma Ordinary.relation (h : Ordinary a b x C D W) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (c : Fin 5 → Scalar) (he : ∀ i, EigenOn B (c i) ρ)
    (hb : ∀ i, Basic (tangent a b) x (c i)) : Relation B c := by
  choose F hF hf hp using fun i => h.mode (hb i) ((ho.eventually_mem hx).mono (he i).2)
  obtain ⟨r,hr,hh⟩ := h.pencil.relation F hF hp
  refine ⟨r,hr,?_⟩
  have ha : AnalyticOnNhd ℝ (fun y => ∑ i, r i*c i y) B := fun y hy =>
    Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (Reg.eigen_analytic ho (he i) y hy)
  have hn : (fun y => ∑ i, r i*c i y) =ᶠ[𝓝 x] (0:Scalar) := by
    filter_upwards [h.submersion.pair_cont.eventually hh,eventually_all.mpr hf] with y hy hy'
    simp only [hy',Function.comp_apply,hy,Pi.zero_apply]
  exact fun _ hy => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hn hy

theorem five_modes (ho : IsOpen B) (hc : IsPreconnected B) (ha : EigenOn B a μ)
    (hb : EigenOn B b ν) (hd : μ ≠ ν) (hr : pairRank B a b = 2)
    (c : Fin 5 → Scalar) (he : ∀ i, EigenOn B (c i) ρ)
    (hz : ∀ i, ∀ x ∈ B, Z a b (c i) x = 0) : Relation B c := by
  have hn : B.Nonempty := by
    by_contra h
    have hi : ¬ Active B a b := fun ⟨x,hx,_⟩ => h ⟨x,hx⟩
    exact absurd ((pair_inactive hi).symm.trans hr) (by decide)
  obtain ⟨x,hx,hx'⟩ := (generic_choice ho hc ha hb hd hr).witness hn
  have hh (i) := Reg.eigen_analytic ho (he i) x hx
  rcases hx' with h|h|h
  · obtain ⟨C,D,h'⟩ := direct_ordinary ho hx ha hb h
    exact h'.relation ho hc hx c he fun i => ⟨hh i,(ho.eventually_mem hx).mono (hz i)⟩
  · obtain ⟨C,D,h'⟩ := direct_ordinary ho hx hb ha h
    apply h'.relation ho hc hx c he
    intro i
    refine ⟨hh i,?_⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    change fderiv ℝ (c i) y (gradient b y ⨯₃ gradient a y) = 0
    rw [← cross_anticomm (gradient a y),map_neg,
      show fderiv ℝ (c i) y (gradient a y ⨯₃ gradient b y) = 0 from hz i y hy,neg_zero]
  obtain ⟨C,D,h'⟩ := shear_ordinary ho hx ha hb h
  apply h'.relation ho hc hx c he
  intro i
  refine ⟨hh i,?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy
  rw [adv,shear_tangent (Reg.eigen_analytic ho ha y hy) (Reg.eigen_analytic ho hb y hy)]
  exact hz i y hy

end Heat.Helmholtz.Fiber
