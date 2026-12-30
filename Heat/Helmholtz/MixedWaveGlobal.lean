module

public import Heat.Helmholtz.MixedWaveLocal

@[expose] public section

/-! The same eight-input charts recover every independent-speed constant-mode pair on a dense open set. -/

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

open Parametric (Menu FirstOrder)
variable {P : Poly (FirstOrder Slot)} {L : Menu (state data) 8}

def Recovers (P : Poly (FirstOrder Slot)) (L : Menu (state data) 8)
    (A B : Scalar) (μ ν σ c t : ℝ) (o : Point) :=
  ∃ j, ∃ C ∈ L j, ∃ z v, ∃ ψ : C.Map o, C.Passes P z v ∧ C.chart.Solves z v ψ ∧
    let T := C.out ψ
    Shows A (decodeA T) ∧ Shows B (decodeB T) ∧
      labels (evaluate o ∘ T) = ![μ,ν,σ,c] ∧ evaluate o (T (rate 4)) = t

theorem Charts.cover (h : Charts P L) (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ht : Triple B₀ A B Z μ ν σ) (hr : pairRank B₀ A B = 3)
    (hz : ∀ x ∈ B₀, Z x = c) (hk : Stationary B₀ (shear A B t) B)
    (hd : Active B₀ (shear A B t) (speedSq (shear A B t))) :
    Generic B₀ (Recovers P L A B μ ν σ c t) := by
  have hw := ConstantMode.generic_wedge ho hc ht hr
  have hg : Generic B₀ (regular (shear A B t) (speedSq (shear A B t))) := by
    apply generic_nonzero ho hc (f:=tangent (shear A B t) (speedSq (shear A B t))) _ hd
    intro x hx
    have hR := shear_ana (Reg.eigen_analytic ho ht.first x hx)
      (Reg.eigen_analytic ho ht.second x hx) t
    exact anaTangent hR (anaDot (anaGrad hR) (anaGrad hR))
  apply localize (hw.and hg)
  intro y hy h'
  have ha' := Reg.eigen_analytic ho ht.first y hy
  have hb' := Reg.eigen_analytic ho ht.second y hy
  have hs : Submersion (shear A B t) B y := ⟨shear_ana ha' hb' t,hb',
    (Cylinder.regular_shear ha' hb' t).mpr (first_regular (wedge_first h'.1))⟩
  obtain ⟨F,hF⟩ := stationary_chart ho hk hy hs
  obtain ⟨U,hU,hu,hx⟩ := h.2 (display A B μ ν σ c t F)
  refine ⟨U,hU,hu,?_⟩
  filter_upwards [ho.eventually_mem hy,hF] with x hB hF'
  rintro ⟨hw',hr'⟩ hU'
  have ha := Reg.eigen_analytic ho ht.first x hB
  have hb := Reg.eigen_analytic ho ht.second x hB
  have hP := ConstantMode.of_global ho ht hr hz hB hw' ha hb
  let q := create ha hb hP (hF' hr')
  obtain ⟨j,C,hC,z,v,ψ,hg,hψ,he⟩ := hx q hU' (fit ha hb hP (hF' hr')) trivial
  refine ⟨j,C,hC,z,v,ψ,hg,hψ,?_⟩
  change C.out ψ = project q at he
  change Shows A (decodeA (C.out (o:=q.center) ψ)) ∧ Shows B (decodeB (C.out ψ)) ∧
    labels (evaluate q.center ∘ C.out ψ) = ![μ,ν,σ,c] ∧
    evaluate q.center (C.out ψ (rate 4)) = t
  rw [he,decode_left,decode_right]
  exact ⟨⟨ha,rfl⟩,⟨hb,rfl⟩,funext fun i => by fin_cases i <;> rfl,rfl⟩

end MixedWave

end Heat.Helmholtz.Rational
