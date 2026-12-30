module

public import Heat.Helmholtz.ConicBundle

@[expose] public section

/-! An analytic determinant propagates a single successful jet test throughout the connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {B : Set Point} {a b c : Scalar} {μ ν σ : ℝ} {p : Point}

theorem propagate (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hp : p ∈ B) (hd : Decisive (input ho hp ht)) :
    Generic B (fun x => ∀ hx : x ∈ B, Decisive (input ho hx ht)) := by
  choose F hF he using analytic_lifts ho ht hp hd
  let A := fun x => slotMatrix (fun i => F i x)
  have hA : AnalyticOnNhd ℝ (fun x => (A x).det) B := by
    intro x hx
    apply analytic_det
    intro i j
    exact (hF i x hx).2.1 j.1 j.2
  have hid : A p = 1 := by
    have hu : (fun i => F i p) = mon := funext he
    exact (congrArg slotMatrix hu).trans slot_identity
  have hz : (A p).det ≠ 0 := by rw [hid,Matrix.det_one]; exact one_ne_zero
  apply (generic_nonzero ho hc hA ⟨p,hp,hz⟩).imp
  intro x hx hdet hx'
  exact slot_decisive (fun i => F i x) (fun i => (hF i x hx).1)
    (fun L hl i => (hF i x hx).2.2 L hl) hdet

theorem generic_unique (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hp : p ∈ B) (hd : Decisive (input ho hp ht)) :
    Generic B (fun x => ∀ d e f, Triple B d e f μ ν σ →
      Agree 12 a b c d e f x → EqOn d a B ∧ EqOn e b B ∧ EqOn f c B) := by
  apply (propagate ho hc ht hp hd).imp
  intro x hx h d e f hs hj
  exact Decisive.unique ho hc hx ht hs (h hx) hj

theorem moving_global (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : RankCase B a b c 3) (hp : p ∈ B) (hm : Umbilic.MovingAt a b c p) :
    Generic B (fun x => ∀ d e f, Triple B d e f μ ν σ →
      Agree 12 a b c d e f x → EqOn d a B ∧ EqOn e b B ∧ EqOn f c B) := by
  obtain ⟨y,hy,hi⟩ := Umbilic.some_seed ht ho hc hr hp hm
  exact generic_unique ho hc ht hy hi.projective.decisive

end Heat.Helmholtz.Conic
