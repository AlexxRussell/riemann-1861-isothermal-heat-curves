module

public import Heat.Helmholtz.RayDirection

@[expose] public section

/-! An additional vertical row arises from the third directional column at any persistent marked root. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open ScalarJet (GA lift solid)
open Heat.Helmholtz.Invertible (Bin cd pd)
variable {Y Z T : ComplexBatch p}

variable {A : Fin 3 → Batch p} {R W : GA (p x)}

open Heat.Helmholtz.Invertible (jet_next)
variable {U : Fin 3 → germs (p x)}


lemma read_low (ha : ∀ i, Jet s (n+1) (A i)) (h : Steady s u x v (n+4) f)
    (hy : Firm s u x v (n+2) Y) :
    Lifted s u x v A (n+1) (readCol 1 f Y) 0 :=
  Lifted.up ha ((stable_col (n:=n+1) 1 (.pos h.down)).eval hy)

lemma selected (hf : VerticalChain s u x v A U (n+4) f F)
    (hg : VerticalChain s u x v A U (n+4) g G)
    (ha : ∀ i, Sense s u x v (n+4) (A i) (U i))
    (hy : Firm s u x v (n+2) Y)
    (hz : ∀ y, (Invertible.order (f y) (g y) 1).eval (Y y) = 0)
    (hv : Probe (readAt p) s u x v) :
    Invertible.jet 1 (f x) (Y x) * Invertible.jet 3 G (Y x) - Invertible.jet 1 (g x) (Y x) * Invertible.jet 3 F (Y x) ∈
      ScalarJet.cvanish (p x) (n+1) := by
  have hj (i) := (ha i).jet.down.down
  have hu (i) := (ha i).down.down.down.base hv (hj i)
  have hm := hf.jet 3 ha hj hu hy
  have hl := hg.jet 3 ha hj hu hy
  have hh := ((read_low hj hf.fixed hy).mul hl).sub ((read_low hj hg.fixed hy).mul hm)
  simp only [zero_mul,zero_add] at hh
  apply hh.silent hv
  funext y
  have he := hz y
  rw [Invertible.order_one,Invertible.skew,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_mul,mul_comm ((Invertible.column 3 (f y)).eval (Y y))] at he
  exact he

end Ray

end Heat.Helmholtz.Rational
