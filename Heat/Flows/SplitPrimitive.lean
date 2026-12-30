module

public import Heat.Flows.SplitScalar

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


def primitive (s : ℝ) (a : ℝ → ℝ) (r : ℝ) := ∫ x in s..r, a x

lemma primitive_deriv (ho : IsOpen J) (hc : IsPreconnected J)
    (hs : s ∈ J) (ha : ContinuousOn a J) (hr : r ∈ J) :
    HasDerivAt (primitive s a) (a r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((ha.mono (hc.ordConnected.uIcc_subset hs hr)).intervalIntegrable)
    (ha.stronglyMeasurableAtFilter ho _ hr) (ha.continuousAt (ho.mem_nhds hr))

lemma primitive_start (s : ℝ) (a : ℝ → ℝ) : primitive s a s = 0 := by simp [primitive]

lemma primitive_smooth (ho : IsOpen J) (hc : IsPreconnected J)
    (hs : s ∈ J) (ha : ∀ r ∈ J, ContDiffAt ℝ ∞ a r) (hr : r ∈ J) :
    ContDiffAt ℝ ∞ (primitive s a) r := by
  have hh : ContDiffOn ℝ ∞ a J := fun _ hx => (ha _ hx).contDiffWithinAt
  have hd := fun r hr => primitive_deriv ho hc hs hh.continuousOn (r := r) hr
  have ht : ContDiffOn ℝ (∞ + 1) (primitive s a) J :=
    (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr
      ⟨fun _ hx => (hd _ hx).differentiableAt.differentiableWithinAt,
        by simp,hh.congr (fun _ hx => (hd _ hx).deriv)⟩
  exact (ht.of_le (by simp)).contDiffAt (ho.mem_nhds hr)

def anchored (s : ℝ) (W : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t => primitive s (W t)

end Split
end Heat.Flows
