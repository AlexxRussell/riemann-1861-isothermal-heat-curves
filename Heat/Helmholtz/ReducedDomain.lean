module

public import Heat.Helmholtz.ReducedFlags

@[expose] public section

/-! The local zero, constant and dependent conditions extend by analytic continuation throughout each connected open domain. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}
variable {A B C : Scalar} {μ ν σ : ℝ} {k : ChartType} {b : Kind} {l : Fin 4}
  {P : Recovery.Cover k A B C μ ν σ o}

variable {U : Set Point}

def On (k : ChartType) (A B C : Scalar) (U : Set Point) : Kind → Prop
  | .zero => ∀ x ∈ U, C x = 0
  | .fixed => Constant U C
  | .left => ¬ Active U (k.left A B) C
  | .right => ¬ Active U (k.right A B) C

lemma dependent_on (k : ChartType) :
    On k A B C U (dependent k) ↔ ¬ Active U A C := by
  cases k <;> rfl

lemma depends (ho : IsOpen U) (hc : IsPreconnected U) (hx : o ∈ U)
    (ha : AnalyticOnNhd ℝ A U) (he : AnalyticOnNhd ℝ C U) :
    ¬ Active U A C ↔ ∀ᶠ x in 𝓝 o, tangent A C x = 0 := by
  constructor
  · intro h
    exact (ho.eventually_mem hx).mono fun x h' => by_contra fun hn => h ⟨x,h',hn⟩
  intro h
  have ht : AnalyticOnNhd ℝ (tangent A C) U := fun x hy => anaTangent (ha x hy) (he x hy)
  have hz : AnalyticOnNhd ℝ (fun _ : Point => (0 : Point)) U := fun _ _ => analyticAt_const
  rintro ⟨x,hy,hn⟩
  exact hn (ht.eqOn_of_preconnected_of_eventuallyEq hz hc hx h hy)

lemma on_iff (ho : IsOpen U) (hc : IsPreconnected U) (hx : o ∈ U)
    (ht : Triple U A B C μ ν σ) (k : ChartType) (b : Kind) :
    On k A B C U b ↔ Occurs k A B C o b := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have he := Reg.eigen_analytic ho ht.third
  have hf (z : ℝ) : (∀ x ∈ U, C x = z) ↔ ∀ᶠ x in 𝓝 o, C x = z := by
    have hz : AnalyticOnNhd ℝ (fun _ : Point => z) U := fun _ _ => analyticAt_const
    exact ⟨fun h => (ho.eventually_mem hx).mono h,fun h _ hy =>
      he.eqOn_of_preconnected_of_eventuallyEq hz hc hx h hy⟩
  cases b with
  | zero => exact hf 0
  | fixed => exact exists_congr hf
  | left =>
    have hh : AnalyticOnNhd ℝ (k.left A B) U := by cases k <;> first | exact ha | exact hb
    exact depends ho hc hx hh he
  | right =>
    have hh : AnalyticOnNhd ℝ (k.right A B) U := by
      cases k
      · exact hb
      · exact ha
      exact fun x hy => (ha x hy).add (hb x hy)
    exact depends ho hc hx hh he

end Reduced

end Heat.Helmholtz.Rational
