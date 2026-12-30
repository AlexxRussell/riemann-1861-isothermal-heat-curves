module

public import Heat.Flows.SnapshotHessian
public import Heat.Flows.SnapshotDimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}


open Bivariate
variable {t s : ℝ} {F G : Labels → ℝ} {w : Scalar}

/-- Four spatial functions suffice to represent any analytic candidate
whose value and Laplacian descend to the connected fibres. -/
def FourSpace (B : Set Point) (f g w c : Scalar) : Prop :=
  ∃ α β δ γ : ℝ, ∀ x ∈ B, c x = α*f x + β*g x + δ + γ*w x

lemma System.four_at (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : obstruction (u t) (u s) p ≠ 0)
    (hw : Space B a b w) (hF : AnalyticAt ℝ F (pair (u t) (u s) p))
    (he : w =ᶠ[𝓝 p] F ∘ pair (u t) (u s))
    (hd : discriminant (normal F (pair (u t) (u s) p)) ≠ 0)
    (hc : Space B a b c) : FourSpace B (u t) (u s) w c := by
  have hf := h.analytic t ht
  have hg := h.analytic s hs
  have hr := first_regular (wedge_first (obstruction_ne hn))
  obtain ⟨G,hG,hg'⟩ := h.profile ht hs hp hr hc
  have hq := pair_continuous (hf _ hp).continuousAt (hg _ hp).continuousAt
  have hpar : ∀ᶠ z in 𝓝 (pair (u t) (u s) p), ∃ d : ℝ, normal G z = d • normal F z := by
    have ha := (obstruction_cont (hf _ hp) (hg _ hp)).eventually_ne hn
    have hd' : ContinuousAt (fun z => discriminant (normal F z)) (pair (u t) (u s) p) := by
      have HH i := (normal_coord hF i).continuousAt
      exact ((continuousAt_const.mul (HH 0)).mul (HH 2)).sub ((HH 1).pow 2)
    apply recover_identity (hf _ hp) (hg _ hp) hr
    filter_upwards [h.dom.eventually_mem hp,ha,hq.eventually hF.eventually_analyticAt,
      hq.eventually hG.eventually_analyticAt,hq.eventually (hd'.eventually_ne hd),
      eventually_eventually_nhds.mpr he,eventually_eventually_nhds.mpr hg']
      with x hx hx' hf' hg'' hd₀ h₁ h₂
    obtain ⟨r,hr⟩ := h.hessian_axis ht hs hx (obstruction_ne hx') hw hf' h₁
    obtain ⟨s',hs'⟩ := h.hessian_axis ht hs hx (obstruction_ne hx') hc hg'' h₂
    have hr' : r ≠ 0 := by
      intro hz
      apply hd₀
      simp [hr,hz,discriminant]
    exact ⟨s'/r,by rw [hr,hs',smul_smul,div_mul_cancel₀ _ hr']⟩
  obtain ⟨r,v,d,j,hh⟩ := Bivariate.span hF hG hd hpar
  have heq : c =ᶠ[𝓝 p] fun y => r*u t y + v*u s y + d + j*w y := by
    filter_upwards [hg',he,hq.eventually hh] with y h₁ h₂ h₃
    rw [h₁,h₂]
    exact h₃
  have hv : AnalyticOnNhd ℝ (fun y => r*u t y + v*u s y + d + j*w y) B :=
    fun _ hy => (((analyticAt_const.mul (hf _ hy)).add
      (analyticAt_const.mul (hg _ hy))).add analyticAt_const).add
        (analyticAt_const.mul (hw.1 _ hy))
  exact ⟨r,v,d,j,fun _ hx => hc.1.eqOn_of_preconnected_of_eventuallyEq hv h.conn hp heq hx⟩


lemma four_mem (ho : IsOpen B) (hf : Space B a b f) (hg : Space B a b g) (hw : Space B a b w)
    (he : FourSpace B f g w c) : Space B a b c := by
  obtain ⟨r,s,d,j,H⟩ := he
  let v : Scalar := fun y => r*f y + s*g y + d
  have hv : AnalyticOnNhd ℝ v B := fun _ hy => ((analyticAt_const.mul (hf.1 _ hy)).add
    (analyticAt_const.mul (hg.1 _ hy))).add analyticAt_const
  have hA : AnalyticOnNhd ℝ (fun y => v y + j*w y) B :=
    fun _ hy => (hv _ hy).add (analyticAt_const.mul (hw.1 _ hy))
  have heq (x : Point) (hx : x ∈ B) : c =ᶠ[𝓝 x] fun y => v y + j*w y :=
    (ho.eventually_mem hx).mono H
  have HL (x : Point) (hx : x ∈ B) :
      laplacian c x = r*laplacian f x + s*laplacian g x + j*laplacian w x := by
    have hh : c =ᶠ[𝓝 x] fun y => 1*v y + j*w y + 0 := by simpa using heq x hx
    rw [lap_congr hh,lap_affine (hv x hx).contDiffAt (hw.1 x hx).contDiffAt,
      one_mul]
    change laplacian (fun y => r*f y + s*g y + d) x + _ = _
    rw [lap_affine (hf.1 x hx).contDiffAt (hg.1 x hx).contDiffAt]
  refine ⟨fun y hy => (hA _ hy).congr (heq _ hy).symm,?_,?_⟩
  · intro z hz x hx y hy
    rw [H _ (on_arc hx).1,H _ (on_arc hy).1,hf.2.1 z hz _ hx _ hy,
      hg.2.1 z hz _ hx _ hy,hw.2.1 z hz _ hx _ hy]
  intro z hz x hx y hy
  rw [HL _ (on_arc hx).1,HL _ (on_arc hy).1,hf.2.2 z hz _ hx _ hy,
    hg.2.2 z hz _ hx _ hy,hw.2.2 z hz _ hx _ hy]

theorem System.four_space (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : obstruction (u t) (u s) p ≠ 0) :
    ∃ w, Space B a b w ∧ ∀ c, Space B a b c ↔ FourSpace B (u t) (u s) w c := by
  have main (w : Scalar) (hw : Space B a b w) :
      ∀ c, FourSpace B (u t) (u s) w c → Space B a b c :=
    fun _ => four_mem h.dom (h.slice ht) (h.slice hs) hw
  by_cases ha : ∀ c, Space B a b c → AffineSpace B (u t) (u s) c
  · refine ⟨_,h.slice ht,fun c => ⟨fun hc => ?_,main _ (h.slice ht) c⟩⟩
    obtain ⟨r,v,d,he⟩ := ha c hc
    exact ⟨r,v,d,0,fun x hx => by simpa using he x hx⟩
  push Not at ha
  obtain ⟨w,hw,hw'⟩ := ha
  obtain ⟨x,hx,hn',F,hF,he,hd⟩ := h.nonlinear_mark ht hs hp hn hw hw'
  exact ⟨w,hw,fun c => ⟨h.four_at ht hs hx hn' hw hF he hd,main w hw c⟩⟩

end Snapshot
end Heat.Flows
