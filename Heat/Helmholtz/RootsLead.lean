module

public import Heat.Helmholtz.RootsStamp

@[expose] public section

/-! Comparison along a vertical strand of the mixed components of the two Hessians. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

open Singular (Lead pairA pairB Step Stable)
open Umbilic (Vec)
open Recovery (strand level)

variable {V : Vec p} {n : ℕ} {i : Fin 3} {f g u v : germs p} {r s : ℝ}

open Singular (prolong_H cmp)
open Recovery (same down)

def mixed (X : Model p) (R : Cube) : Point :=
  part R (axisB X) (trans (axisA X) (axisB X))

lemma lead_A (h : Step M X Y V n) (i : Fin 3) :
    Lead V n i (leanA X) (leanA Y) (mixed X (pairA X Y V n) i) := by
  have hh := prolong_H h.ordinary.first h.previous.first i h.contact.field h.contact.last
  rw [Model.field,Singular.seed_cross] at hh
  unfold mixed
  rw [Singular.part_symm h.kernel.first]
  exact hh

lemma lead_B (h : Step M X Y V n) (i : Fin 3) :
    Lead V n i (leanB X) (leanB Y) (mixed X (pairB X Y V n) i) := by
  have hh := prolong_H h.ordinary.last h.previous.last i h.contact.field h.contact.last
  rw [Model.field,Singular.seed_cross] at hh
  unfold mixed
  rw [Singular.part_symm h.kernel.last]
  exact hh

lemma lead_U (h : Step M X Y V n) :
    cmp (strand V n) (Y.U 0 0) = cmp (strand V n) (X.U 0 0) := by
  have hu : Y.U 0 0 - X.U 0 0 ∈ Recovery.jet (strand V n) 2 :=
    ((h.left.trackU.compare h.right.trackU h.ordinary.first h.ordinary.last).depth
      (h.label.slope.le (by decide))).value
  exact same (down hu)

lemma lead_tilt (h : Step M X Y V n) (he : Y.stamp = X.stamp) (i : Fin 3)
    (hx : tilt X = 0) (hy : tilt Y = 0) :
    (evaluate p (leanA X) - pivot X * evaluate p (leanB X)) * mixed X (pairA X Y V n) i +
    (coeff X.U 0 0 * evaluate p (leanB X) - pivot X * evaluate p (leanA X)) *
      mixed X (pairB X Y V n) i = 0 := by
  obtain ⟨ha,hb,_,_⟩ := values he
  have hh := lead_A h i
  have hk := lead_B h i
  have hv : cmp (strand V n) (2*Y.V 0 0) = cmp (strand V n) (2*X.V 0 0) := by
    rw [map_mul,map_mul,h.contact.value]
  have hm := (((lead_sq hh ha).sub ((lead_mul hh hk ha).scale hv)).add
    ((lead_sq hk hb).scale (lead_U h))).zero
  simp only [← mul_assoc] at hm
  have ht := hm hx hy
  rw [map_mul,map_ofNat] at ht
  unfold pivot coeff
  linear_combination ht/2

end Heat.Helmholtz.Roots
