module

public import Heat.Helmholtz.WideWaveSpeed
public import Heat.Helmholtz.JetCoverage

@[expose] public section

/-! Away from constant shears the moving rank-one case has a dense open set of ordinary centres. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ r : ℝ}
open Line (pack)
open Fiber.Envelope (slope_ana shear)

open MixedWave (Stationary)

def Ordinary (a b : Scalar) (p : Point) :=
  ∀ (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p),
    Clear (Null.atPoint ha) (Null.atPoint hb)

lemma variable_slope (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ha : AnalyticOnNhd ℝ a B₀) (hb : AnalyticOnNhd ℝ b B₀)
    (hp : HasNonzero B₀ (fun y => wedge a b y 0))
    (hd : ∀ y ∈ B₀, disc (wedge a b y) = 0)
    (hn : ¬ ∃ t, Stationary B₀ (shear a b t) b) : Generic B₀ (Ordinary a b) := by
  obtain ⟨S,hs,hb₀,hS,hp'⟩ := generic_nonzero ho hc
    (fun y hy => anaCoord (anaWedge (ha y hy) (hb y hy)) 0) hp
  have hg (y) (hy : y ∈ S) := slope_ana (ha y (hb₀ hy)) (hb y (hb₀ hy)) (hp' y hy)
  apply ScalarJet.restrict_generic hb₀ hS
  apply ScalarJet.generic_of_regions hs
  intro U hu hnu hU
  have hex : ∃ y ∈ U, gradient (Fiber.Envelope.slope a b) y ≠ 0 := by
    by_contra! hf
    obtain ⟨x,hx⟩ := hnu
    apply hn
    refine ⟨Fiber.Envelope.slope a b x,fixed_speed ho hc ha hb (hb₀ (hU hx)) (hp' x (hU hx)) hd ?_⟩
    apply constant_germ
    filter_upwards [hu.eventually_mem hx] with y hy
    have hh := hg y (hU hy)
    exact ⟨hh,fun u => by rw [D_grad u hh,hf y hy,zero_dotProduct]⟩
  obtain ⟨x,hx,hx'⟩ := hex
  obtain ⟨V,hV,hv,hxv⟩ := mem_nhds_iff.mp ((hu.eventually_mem hx).and
    ((anaGrad (hg x (hU hx))).continuousAt.eventually_ne hx'))
  refine ⟨V,hv,⟨x,hxv⟩,fun _ h => (hV h).1,?_⟩
  intro y hy ha' hb'
  have hh := hU (hV hy).1
  exact moving ha' hb' (hp' y hh) ((ho.eventually_mem (hb₀ hh)).mono hd) (hV hy).2

end WideWave

end Heat.Helmholtz.Rational
