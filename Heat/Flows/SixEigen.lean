module

public import Heat.Flows.SixSolution
public import Heat.Flows.VisibleSpectrum

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}

variable {B : Set Point} {a b u : Scalar} {x : Point}

variable {E : Point → Point → Prop} {I : Set ℝ} {t : ℝ} {w : ℝ → Scalar}
open Snapshot


open Heat.Helmholtz

/-- A nonzero eigenvalue cannot occur, even on a single connected
regular open patch and under the weaker arc condition. -/
theorem eigen (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    {μ : ℝ} (hn : μ ≠ 0) (hu : EigenOn B u μ) (hd : basicOnArcs a b B u) :
    EqOn u 0 B := by
  have ha := Reg.eigen_analytic h.dom hu
  have hi (n : ℕ) : EqOn (laplacian^[n] u) (fun z => μ^n*u z) B := by
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply',lap_congr (ih.eventuallyEq_of_mem (h.dom.mem_nhds hz))]
      have hl := lap_affine (ha z hz).contDiffAt (ha z hz).contDiffAt (μ^n) 0 0
      simp only [zero_mul,add_zero,hu.2 z hz] at hl
      simp only [hl,pow_succ,mul_assoc]
  have hz := m.nilpotent_slice hr h hc Fits.arc
    (Frequencies.stable_eigen h.dom hu (arcs_iff.mpr hd))
  intro z hx
  exact (mul_eq_zero.mp (((hi 4) hx).symm.trans (hz hx))).resolve_left (pow_ne_zero _ hn)

end Pencil
end Six
end Heat.Flows
