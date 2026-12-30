module

public import Heat.Helmholtz.FibreCompatible

@[expose] public section

/-! The ordinary guards only depend on the marked initial state. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

open Ray (area minor gateAt Seen)
variable {U V : ∀ x, Umbilic.Vec (p x)} {D : Ray.Source p}

def Saw (s : I → Batch p) (n : ℕ) (U : ∀ x, Umbilic.Vec (p x)) :=
  ∀ i, Jet s n (fun x => U x i)

lemma Saw.down (h : Saw s (n+1) U) : Saw s n U := fun i => (h i).down

lemma Saw.dot (h : Saw s n U) (k : Saw s n V) : Jet s n (fun x => U x ⬝ᵥ V x) := by
  convert Jet.sum (fun i => (h i).mul (k i)) using 1
  funext x
  simp only [dotProduct,Finset.sum_apply,Pi.mul_apply]

lemma Saw.cross (h : Saw s n U) (k : Saw s n V) : Saw s n (fun x => U x ⨯₃ V x) := by
  intro i
  fin_cases i
  · exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

lemma Saw.transport (h : Saw s n U) (k : Saw s (n+1) V) :
    Saw s n (fun x => Umbilic.transport (U x) (V x)) :=
  fun i => h.dot (V:=fun x => Line.grad (V x i)) (k i).lower

lemma grad (h : Jet s (n+1) f) : Saw s n (fun x => Line.grad (f x)) := h.lower

lemma know_area (h : Jet s 3 f) (k : Jet s 3 g) :
    Known (readAt p) s (fun x => area (f x) (g x)) := by
  have hv := (grad h).cross (grad k)
  exact (hv.dot hv).base

lemma know_minor (h : Jet s 3 f) (k : Jet s 3 g) :
    Saw s 0 (fun x => minor (f x) (g x)) := by
  have hv := (grad h).cross (grad k)
  have hg : Saw s 2 (fun x => Singular.gramVec (f x) (g x)) := by
    intro i
    fin_cases i
    · exact (grad h).dot (grad h)
    · exact (grad h).dot (grad k)
    exact (grad k).dot (grad k)
  have hm := hv.down.transport hg
  exact hm.down.cross (hv.down.down.transport hm)

lemma detector_known (h : Seen s 12 D) : Known (readAt p) s (gateAt D) := by
  have hu (i) := (h i).1.le (show 3 ≤ 12 by decide)
  have hr (i) := (h i).2
  have hw := know_minor (hu 0) (hu 1)
  exact (((((((hr 0).sub (hr 1)).mul ((hr 0).sub (hr 2))).mul ((hr 1).sub (hr 2))).mul
    (know_area (hu 0) (hu 1))).mul (know_area (hu 1) (hu 2))).mul
    (know_area (hu 2) (hu 0))).mul (hw.dot hw).base

end Fibre

end Heat.Helmholtz.Rational
