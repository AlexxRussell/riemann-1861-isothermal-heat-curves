module

public import Heat.Flows.WaveSpectrum

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

theorem admissible (h : Chart B a b) (hx : x ∈ B)
    (hf : ¬ FiniteDimensional ℝ (traces B (fibres a b) I x d)) : direction a b x d := by
  by_contra hn
  have h₀ : traces B (fibres a b) I x d = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change signal u I x d = 0
    funext t
    by_contra he
    exact hn (effective h hx hu.1 (fun s hs => on_components (hu.2 s hs)) t.property he)
  exact hf (by rw [h₀]; infer_instance)


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {ι : Type*} [Fintype ι]

namespace Images
variable (S : Images B (fibres a b) ι L) [DiscreteTopology L]
include S

theorem dense_rank (h : Chart B a b) (hi : IsOpen I) (ht : I.Nonempty)
    (i : ι) (hd : S.lin i d ≠ 0) (U : Set Point) (ho : IsOpen U) (hn : U.Nonempty)
    (hs : U ⊆ B) :
    ∃ p ∈ U, ∃ v, direction a b p v ∧ ¬ FiniteDimensional ℝ (traces B (fibres a b) I p v) := by
  obtain ⟨W,hW,hw⟩ := residual h.dom hi ht (S.infinite i hd 0)
  have hg := dense_iInter_of_isOpen_nat (f := W) (fun n => (hW n).1) (fun n => (hW n).2)
  obtain ⟨p,hp,hw'⟩ := hg.inter_open_nonempty U ho hn
  obtain ⟨j,hj⟩ := hw p ⟨hs hp,hw'⟩
  exact ⟨p,hp,axis j,admissible h (hs hp) hj,hj⟩

end Images
end Frequencies
end Heat.Flows
