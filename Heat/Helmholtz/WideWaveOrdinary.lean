module

public import Heat.Helmholtz.WideWaveVariable
public import Heat.Helmholtz.FixedNormal

@[expose] public section

/-! Unless a fixed shear has fibrewise constant speed in one of two orderings, the order-six menu applies generically. -/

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

def Fixed (B₀ : Set Point) (a b : Scalar) :=
  (∃ t, Stationary B₀ (shear a b t) b) ∨ Stationary B₀ (shear b a 0) a

lemma generic (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ht : Triple B₀ a b c μ ν σ) (hr : pairRank B₀ a b = 3)
    (hf : ¬ Fixed B₀ a b) : Generic B₀ (Ordinary a b) := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  by_cases hq : HasNonzero B₀ (fun y => disc (wedge a b y))
  · have hd : AnalyticOnNhd ℝ (fun y => disc (wedge a b y)) B₀ := by
      intro x hx
      have hh := anaWedge (ha _ hx) (hb _ hx)
      have h₀ : AnalyticAt ℝ (fun _ : Point => (4:ℝ)) x := analyticAt_const
      exact ((h₀.mul (anaCoord hh 0)).mul (anaCoord hh 2)).sub ((anaCoord hh 1).pow 2)
    apply ((ConstantMode.generic_wedge ho hc ht hr).and
      ((skew_generic ho hc ht hr).and (generic_nonzero ho hc hd hq))).imp
    intro x hx h ha' hb'
    exact invertible ha' hb' h.1 (ConstantMode.plane_of_three hr hx) h.2.1 h.2.2
  have hd := zero_on hq
  by_cases hp : HasNonzero B₀ (fun y => wedge a b y 0)
  · exact variable_slope ho hc ha hb hp hd (fun h => hf (.inl h))
  obtain ⟨⟨x,hx,hp'⟩,hd',he⟩ := Fiber.Singular.reverse_access ha hb hr hd hp
  apply False.elim
  apply hf
  right
  refine fixed_speed ho hc hb ha hx hp' hd' ?_
  filter_upwards [ho.eventually_mem hx] with y hy
  rw [Fiber.Envelope.slope,he y hy,zero_mul,zero_div]

end WideWave

end Heat.Helmholtz.Rational
