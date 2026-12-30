module

public import Heat.Flows.AnalyticProfile
public import Heat.Flows.SnapshotAffine
public import Heat.Flows.HeatGevrey

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


open Heat.Helmholtz
open scoped ContDiff


/-- Analytic coordinates with a prescribed line of Gram matrices on
each regular arc. The drift varies affinely in the same parameter. -/
structure LineChart (B : Set Point) (f g : Scalar) (A D : Labels → Point) (W V : Labels → Labels)
    : Prop where
  dom : IsOpen B
  first : AnalyticOnNhd ℝ f B
  second : AnalyticOnNhd ℝ g B
  reg : ∀ p ∈ B, regular f g p
  image : ∀ p ∈ B, ∃ r : ℝ, gram f g p = A (pair f g p) + r • D (pair f g p)
    ∧ drift f g p = W (pair f g p) + r • V (pair f g p)
  varies : ∀ U ⊆ B, IsOpen U → ∀ p ∈ U, arcRank f g U p = 2

variable {B U : Set Point} {f g a : Scalar} {p : Point} {F G : Labels → ℝ}
    {A D : Labels → Point} {W V : Labels → Labels}

lemma recover_identity {P : Labels → Prop} (hf : AnalyticAt ℝ f p)
    (hg : AnalyticAt ℝ g p) (hr : regular f g p)
    (h : ∀ᶠ x in 𝓝 p, P (pair f g x)) : ∀ᶠ q in 𝓝 (pair f g p), P q := by
  obtain ⟨σ,hσ,hc,he⟩ := analytic_section hf hg hr
  have ht : Tendsto σ (𝓝 (pair f g p)) (𝓝 p) := by simpa only [hσ] using hc.continuousAt.tendsto
  filter_upwards [ht.eventually h,he] with z hz hz'
  rwa [hz'] at hz

lemma analytic_factor (ho : IsOpen B) (hp : p ∈ B) (hf : AnalyticAt ℝ f p)
    (hg : AnalyticAt ℝ g p) (hr : regular f g p)
    (ha : AnalyticAt ℝ a p) (hb : basicOnArcs f g B a) :
    ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair f g p) ∧ a =ᶠ[𝓝 p] F ∘ pair f g := by
  obtain ⟨F,_,he⟩ := local_profile ho hp hf.contDiffAt hg.contDiffAt hr ha.contDiffAt hb
  obtain ⟨σ,hσ,hc,hq⟩ := analytic_section hf hg hr
  have ht : Tendsto σ (𝓝 (pair f g p)) (𝓝 p) := by simpa only [hσ] using hc.continuousAt.tendsto
  have ha' : AnalyticAt ℝ a (σ (pair f g p)) := hσ.symm ▸ ha
  refine ⟨F,(ha'.comp hc).congr ?_,he⟩
  filter_upwards [ht.eventually he,hq] with z hz hz'
  exact hz.trans (congrArg F hz')

namespace LineChart

def transverse (D : Labels → Point) (V : Labels → Labels) (F : Labels → ℝ) (z : Labels) :=
  normal F z ⬝ᵥ D z + fderiv ℝ F z (V z)

def reduce (A : Labels → Point) (W : Labels → Labels) (F : Labels → ℝ) (z : Labels) :=
  normal F z ⬝ᵥ A z + fderiv ℝ F z (W z)

lemma expression (h : LineChart B f g A D W V) (hp : p ∈ B)
    (hF : ContDiffAt ℝ 2 F (pair f g p)) (he : a =ᶠ[𝓝 p] F ∘ pair f g) {r : ℝ}
    (hr : gram f g p = A (pair f g p) + r • D (pair f g p) ∧
      drift f g p = W (pair f g p) + r • V (pair f g p)) :
    laplacian a p = reduce A W F (pair f g p) + r * transverse D V F (pair f g p) := by
  rw [lap_congr he,lap_chain (h.first _ hp).contDiffAt (h.second _ hp).contDiffAt hF,
    hr.1,hr.2,dotProduct_add,dotProduct_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul]
  unfold reduce transverse
  ring

lemma eliminate (h : LineChart B f g A D W V) (hp : p ∈ B)
    (hF : ContDiffAt ℝ 2 F (pair f g p)) (he : a =ᶠ[𝓝 p] F ∘ pair f g)
    (hh : basicOnArcs f g B (laplacian a)) :
    transverse D V F (pair f g p) = 0 ∧ laplacian a p = reduce A W F (pair f g p) := by
  obtain ⟨U,ho,_,hu,hs⟩ := neighborhood_ball
    ((show ∀ᶠ x in 𝓝 p, x ∈ B from h.dom.mem_nhds hp).and (eventually_eventually_nhds.mpr he))
  have hub : U ⊆ B := fun _ hx => (hs _ hx).1
  have hr := h.varies _ hub ho p hu
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ arc f g U p, gram f g y ≠ gram f g p := by
    by_contra! hh'
    have h₁ : arcRank f g U p = 1 :=
      rankOn_one (fun x hx z hz => (hh' x hx).trans (hh' z hz).symm)
    omega
  have hyu := (on_arc hy).1
  have hq := pair_eq_iff.mpr (on_arc hy).2
  obtain ⟨r,h₁⟩ := h.image p hp
  obtain ⟨s,h₂⟩ := h.image y (hub hyu)
  have hL := h.expression hp hF he h₁
  have hR := h.expression (hub hyu) (F := F) (by rwa [hq]) (hs _ hyu).2 h₂
  rw [hq] at hR h₂
  have hn : r-s ≠ 0 := sub_ne_zero.mpr (fun he' => hne (by rw [h₁.1,h₂.1,he']))
  have hc := hh p hp p (mem_arc _ _ hp) y (Snapshot.arc_subset hub hu hy)
  have h₀ : transverse D V F (pair f g p) = 0 := by
    apply (mul_eq_zero.mp (show (r-s) * transverse D V F (pair f g p) = 0 by
      linear_combination hc - hL + hR)).resolve_left hn
  exact ⟨h₀,by simpa [h₀] using hL⟩


lemma reduce_germ (h : LineChart B f g A D W V) (hp : p ∈ B)
    (hF : AnalyticAt ℝ F (pair f g p)) (he : a =ᶠ[𝓝 p] F ∘ pair f g)
    (hh : basicOnArcs f g B (laplacian a)) :
    (transverse D V F =ᶠ[𝓝 (pair f g p)] 0) ∧
      laplacian a =ᶠ[𝓝 p] reduce A W F ∘ pair f g := by
  have hc := pair_continuous (h.first _ hp).continuousAt (h.second _ hp).continuousAt
  have hg : ∀ᶠ x in 𝓝 p, transverse D V F (pair f g x) = 0 ∧
      laplacian a x = reduce A W F (pair f g x) := by
    filter_upwards [h.dom.mem_nhds hp,hc.eventually hF.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with x hx ha hb
    exact h.eliminate hx ha.contDiffAt hb hh
  exact ⟨recover_identity (P := fun q => transverse D V F q = 0) (h.first _ hp) (h.second _ hp)
    (h.reg p hp) (hg.mono fun _ hz => hz.1),hg.mono fun _ hz => hz.2⟩

open Thermal

variable {I : Set ℝ} {t : ℝ} {u : ℝ → Scalar}

theorem iterate_basic (ho : IsOpen B) (hi : IsOpen I) (hu : ClassicalOn B I u)
    (hb : ∀ t ∈ I, basicOnArcs f g B (u t)) (n : ℕ) :
    ClassicalOn B I (timeLap^[n] u) ∧
      ∀ t ∈ I, basicOnArcs f g B ((timeLap^[n] u) t) := by
  induction n with
  | zero => exact ⟨hu,hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.derivative ho hi,fun _ ht => lap_basic hi ih.1.heat ih.2 ht⟩

/-- The entire sequence of time derivatives has analytic profiles,
and the same transverse equation holds at every order. Each assertion
is local in the label space, allowing disconnected fibres. -/
theorem jets (h : LineChart B f g A D W V) (hi : IsOpen I) (hu : ClassicalOn B I u)
    (hb : ∀ t ∈ I, basicOnArcs f g B (u t)) (hp : p ∈ B) (ht : t ∈ I) :
    ∃ H : ℕ → Labels → ℝ, ∀ n : ℕ,
      AnalyticAt ℝ (H n) (pair f g p) ∧
      ((timeLap^[n] u) t =ᶠ[𝓝 p] H n ∘ pair f g) ∧
      (transverse D V (H n) =ᶠ[𝓝 (pair f g p)] 0) ∧
      H (n+1) =ᶠ[𝓝 (pair f g p)] reduce A W (H n) := by
  have hf := h.first _ hp
  have hg := h.second _ hp
  have hr := h.reg p hp
  have hh (n : ℕ) := iterate_basic h.dom hi hu hb n
  have h' (n : ℕ) := analytic_factor h.dom hp hf hg hr
    ((hh n).1.spatial_analytic h.dom hi t ht p hp) ((hh n).2 t ht)
  choose H hH hrep using h'
  refine ⟨H,fun n => ?_⟩
  have he := h.reduce_germ hp (hH n) (hrep n)
    (lap_basic hi (hh n).1.heat (hh n).2 ht)
  refine ⟨hH n,hrep n,he.1,recover_identity (P := fun q => H (n+1) q = reduce A W (H n) q)
    hf hg hr ?_⟩
  have he' := hrep (n+1)
  rw [Function.iterate_succ_apply'] at he'
  exact he'.symm.trans he.2

end LineChart
end Heat.Flows
