module

public import Heat.Helmholtz.MixedWaveDisplay

@[expose] public section

/-! A fixed analytic display on each small region suffices for generic recovery throughout the domain. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open Null (germs)
open Line (evaluate)
open Fiber (Submersion)
open Recovery (table table_tracks table_at)
open Fibre (Shows)
open BiWave (Stack traceD trace_shows mix)
open ConstantMode (Pair)
open Fiber.Envelope (shear shear_ana)
variable {o : Point} {μ ν σ c t : ℝ}
  {A B Z R Y : Scalar} {B₀ : Set Point} {F : Labels → ℝ}

lemma localize {P Q : Point → Prop} (hg : Generic B₀ P)
    (h : ∀ x ∈ B₀, P x → ∃ U, IsOpen U ∧ Dense U ∧ ∀ᶠ y in 𝓝 x, P y → y ∈ U → Q y) :
    Generic B₀ Q := by
  obtain ⟨S,hs,hb,hd,hp⟩ := hg
  let V := {y | y ∈ B₀ ∧ Q y}
  refine ⟨interior V,isOpen_interior,fun _ hy => (interior_subset hy).1,
    hd.trans (closure_minimal ?_ isClosed_closure),fun _ hy => (interior_subset hy).2⟩
  intro x hx
  obtain ⟨U,ho,hu,hq⟩ := h x (hb hx) (hp x hx)
  obtain ⟨W,hW,hw,hx'⟩ := mem_nhds_iff.mp ((hs.eventually_mem hx).and hq)
  have hi : W ∩ U ⊆ V := by
    intro y hy
    obtain ⟨hs',hq'⟩ := hW hy.1
    exact ⟨hb hs',hq' (hp y hs') hy.2⟩
  rw [mem_closure_iff_frequently]
  exact ((mem_closure_iff_frequently.mp (hu x)).and_eventually
    (hw.eventually_mem hx')).mono fun _ hy => interior_maximal hi (hw.inter ho) ⟨hy.2,hy.1⟩

def Stationary (B₀ : Set Point) (R B : Scalar) :=
  ∀ x ∈ B₀, adv (tangent R B) (speedSq R) x = 0

lemma stationary_chart (ho : IsOpen B₀) (hd : Stationary B₀ R B) (hx : o ∈ B₀)
    (hs : Submersion R B o) :
    ∃ F, ∀ᶠ y in 𝓝 o, regular R (speedSq R) y → SpeedChart R B F y := by
  have hy : Fiber.Basic (tangent R B) o (speedSq R) :=
    ⟨anaDot (anaGrad hs.aa) (anaGrad hs.aa),(ho.eventually_mem hx).mono hd⟩
  obtain ⟨F,hF,he⟩ := hs.factor hy
  refine ⟨F,?_⟩
  filter_upwards [hs.near,hs.pair_cont.eventually hF.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hs' hF' he'
  exact fun hr => ⟨hs',hF',he',hr⟩

end MixedWave

end Heat.Helmholtz.Rational
