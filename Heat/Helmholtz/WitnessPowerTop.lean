module

public import Heat.Helmholtz.WitnessPowerScale

@[expose] public section

/-! Carry only the highest weighted terms through the first and second directional derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

structure Peak where
  u : ℝ
  v : ℝ
  ux : ℝ
  vz : ℝ
  l : ℝ
  X : ℝ
  Y : ℝ

namespace Peak
variable (e : Peak)
def s := e.ux - e.vz
def M (k : ℕ) := -e.u * (k*e.v)
def N := -e.u * e.vz
def J (k : ℕ) := k*e.v^3 + e.u*e.v*e.s - e.u^2*e.l
def WJ (k : ℕ) :=
  3*k*e.v^2*e.N + (e.M k*e.v + e.u*e.N)*e.s + e.u*e.v*e.X -
  2*e.u*e.M k*e.l - e.u^2*e.Y
def minor (k : ℕ) :=
  e.v*e.WJ k - e.N*e.J k + (2*k-2:ℝ)*e.v^2*e.J k

end Peak

structure Leading (d : Data) (n : ℕ) (e : Peak) : Prop where
  degree : 2 ≤ n
  lu : Lead (n+1) d.u e.u
  lv : Lead n d.v e.v
  lx : Lead (n-1) d.ux e.ux
  lz : Lead (n-1) d.vz e.vz
  ll : Lead (n-2) d.l e.l
  lX : Lead (2*n-1) d.X e.X
  lY : Lead (2*n-2) d.Y e.Y

variable {n : ℕ} {d : Data} {e : Peak}

lemma Leading.ls (h : Leading d n e) : Lead (n-1) d.s e.s := h.lx.sub h.lz

lemma Leading.lM (h : Leading d n e) (k : ℕ) : Lead (2*n+1) (d.M k) (e.M k) := by
  have hn := h.degree
  have h₀ := (h.lv.times k).add (h.ll.up (by omega))
  exact (((h.lv.mul h.lx).up (by omega)).sub ((h.lu.mul h₀).cast (by omega : _ = 2*n+1))).change
    (by unfold Peak.M;ring)

lemma Leading.lN (h : Leading d n e) : Lead (2*n) d.N e.N := by
  have hn := h.degree
  exact (((h.lv.mul h.ll).up (by omega)).sub ((h.lu.mul h.lz).cast (by omega : _ = 2*n))).change
    (by unfold Peak.N;ring)

lemma Leading.diff (h : Leading d n e) :
    Lead ((n+1)*2) (fun p => d.v p^2-d.u p^2) (0-e.u^2) :=
  ((h.lv.pow 2).up (by omega)).sub (h.lu.pow 2)

lemma Leading.lJ (h : Leading d n e) (k : ℕ) : Lead (3*n) (d.J k) (e.J k) := by
  have hn := h.degree
  have ha := ((h.lv.pow 3).times k).cast (by omega : _ = 3*n)
  have hb := ((h.lu.mul h.lv).mul h.ls).cast (by omega : _ = 3*n)
  have hc := (h.diff.mul h.ll).cast (by omega : _ = 3*n)
  exact ((ha.add hb).add hc).change (by unfold Peak.J;ring)

end Power

end Heat.Helmholtz.Witness
