module

public import Heat.Helmholtz.StiffField

@[expose] public section

/-! The scalar atlas reconstructs a triple of eigenfunctions with identically vanishing Jacobian. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}


namespace Bundle

variable (D : Bundle p)

def modes : Fin 3 → Batch p :=
  ![D.r - const p D.kappa * D.b,D.b,D.X 0 + const p D.offset * D.b]

lemma eigen (i : Fin 3) : lap (D.modes i) = const p (D.rates i) * D.modes i := by
  fin_cases i
  · change lap (D.r - const p D.kappa * D.b) =
      const p D.mu * (D.r - const p D.kappa * D.b)
    rw [Ray.lap_sub,D.drift,Ray.lap_fixed,D.wave,D.const_eta]
    ring
  · exact D.wave
  change lap (D.X 0 + const p D.offset * D.b) =
    const p D.sigma * (D.X 0 + const p D.offset * D.b)
  rw [lap_add,D.lap_chain,Ray.lap_fixed,D.wave,D.drift]
  change D.X 2 * D.W + D.X 1 * _ + _ = _
  rw [D.energy,Q,D.const_delta]
  ring

lemma jac : Ray.jacobian D.modes = 0 := by
  simp only [Ray.jacobian,modes,vector,dotProduct,cross_apply,Fin.sum_univ_three,Matrix.cons_val,
    d_sub,d_add,D.chain,d_mul,d_const,zero_mul,zero_add]
  ring

def source : Ray.Source p where
  modes := D.modes
  rates := D.rates
  eigen := D.eigen
  zero := D.jac

end Bundle

end Stiff

end Heat.Helmholtz.Rational
