module

public import Heat.Flows.WaveBound
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

/-- Nonzero entire eigenmodes with nonzero eigenvalue cannot be
stationary on a spatial open set. -/
lemma regular_mode (hf : Eigen f μ) (hμ : μ ≠ 0) (hx : f x ≠ 0) :
    IsOpen {y | gradient f y ≠ 0} ∧ Dense {y | gradient f y ≠ 0} := by
  have ha := Reg.eigen_analytic isOpen_univ (hf.onSet univ)
  have hg : AnalyticOnNhd ℝ (gradient f) univ :=
    fun z hz => anaGrad (ha z hz)
  refine ⟨isOpen_ne_fun (continuous_iff_continuousAt.mpr
    (fun z => (hg z (mem_univ _)).continuousAt)) continuous_const,?_⟩
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨z,hz⟩
  by_contra hh
  have he : gradient f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hz] with y hy
    by_contra hn
    exact hh ⟨y,hy,hn⟩
  have hz' : gradient f = fun _ => 0 := funext fun y =>
    hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (mem_univ z) he (mem_univ y)
  apply mul_ne_zero hμ hx
  rw [← hf.2 x,lap_trace (ha x (mem_univ _)),hz']
  simp

def spectrumAt (B : Set Point) (E : Point → Point → Prop) (x : Point) :=
  {μ | μ ≠ 0 ∧ ∃ f, Eigen f μ ∧ descends B E f ∧ f x ≠ 0}

/-- An infinite set of entire eigenvalues forces infinite directional
rank on a residual subset, even if some of the modes have critical
points at the specified base point. -/
theorem residual (ho : IsOpen B) (hi : IsOpen I) (ht : I.Nonempty)
    (h : (spectrumAt B E x).Infinite) :
    ∃ U : ℕ → Set Point, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧
      ∀ y ∈ B ∩ ⋂ n, U n, ∃ i : Fin 3, ¬ FiniteDimensional ℝ (traces B E I y (axis i)) := by
  let μ := (h.natEmbedding _).trans (Function.Embedding.subtype _)
  have hμ (n : ℕ) : μ n ∈ spectrumAt B E x := (h.natEmbedding _ n).property
  choose f he hd hx using fun n => (hμ n).2
  refine ⟨fun n => {y | gradient (f n) y ≠ 0},
    fun n => regular_mode (he n) (hμ n).1 (hx n),?_⟩
  rintro y ⟨hy,hU⟩
  by_contra! hh
  apply (infinite_range_of_injective μ.injective)
  apply (Set.finite_iUnion (fun i => finite_spectrum ho hi ht hy (hh i))).subset
  rintro _ ⟨n,rfl⟩
  have hn : gradient (f n) y ≠ 0 := mem_iInter.mp hU n
  obtain ⟨i,hj⟩ := Function.ne_iff.mp hn
  exact mem_iUnion.mpr ⟨i,f n,(he n).onSet B,hd n,by rw [dot_axis]; exact hj⟩

end Frequencies
end Heat.Flows
