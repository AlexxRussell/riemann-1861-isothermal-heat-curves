module

public import Heat.Helmholtz.RootsSplit

@[expose] public section

/-! The anisotropy, mixed and coupling coefficients expressed without divisions. -/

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

def diag (X : Model p) (z : ℂ) :=
  (z-opp X z)*skew (normal X z) (vec (axisB X)) (pencil (formA X) (formB X) z) -
    (↑(area X))^2*(right X z-z*left X z)

def off (X : Model p) (z : ℂ) :=
  (z-opp X z)*shear (normal X z) (vec (axisB X)) (pencil (formA X) (formB X) z)

def drift (X : Model p) (z : ℂ) :=
  -(↑(area X))^2*(right X z-opp X z*left X z)

def test (X : Model p) (z : ℂ) := diag X z ^ 2 + radius X z * off X z ^ 2

lemma Root.row (hz : Root X z) (h : Kernel X R S) (hs : System M X) :
    Coupled (vec (axisA X)) (vec (axisB X)) (poly R S z) (poly R S (opp X z))
      (diag X z) (off X z) (drift X z) := by
  have hn : size (normal X z) (vec (axisB X)) ≠ 0 := by
    rw [normal,arm_size]
    exact regular hs
  funext i
  have hh := Singular.contraction (harmonic h.first h.last z) (hz.radical h) hn
    (pencil (formA X) (formB X) z) i
  have hsize : size (normal X z) (vec (axisB X)) = ↑(area X) := by
    rw [normal,arm_size,vec_size,area]
  have hcross : trans (normal X z) (vec (axisB X)) = trans (vec (axisA X)) (vec (axisB X)) :=
    arm_cross _ _ _
  rw [hsize,hcross] at hh
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diag,off,drift]
  linear_combination (↑(area X))^2*(hz.reduce h hs i) - (z-opp X z)*hh

lemma Root.force (hz : Root X z) (h : Kernel X R S) (hs : System M X)
    (hc : drift X z = 0 ∨ poly R S (opp X z) = 0) (hd : test X z ≠ 0) :
    poly R S z = 0 :=
  uncoupled (harmonic h.first h.last z) (hz.radical h) (regular hs) (hz.row h hs) hc hd

lemma Root.both (hz : Root X z) (h : Kernel X R S) (hs : System M X)
    (hn : z ≠ opp X z) (hb : off X z ≠ 0)
    (hc : drift X z ≠ 0) (hd : drift X (opp X z) ≠ 0) :
    poly R S z = 0 := by
  have he := hz.other.row h hs
  rw [opp_opp] at he
  have hu := cross_only (harmonic h.first h.last _) (harmonic h.first h.last _)
    (hz.other.radical h) (hz.radical h) hn.symm he hd
  have hv := cross_only (harmonic h.first h.last _) (harmonic h.first h.last _)
    (hz.radical h) (hz.other.radical h) hn (hz.row h hs) hc
  exact of_cross (harmonic h.first h.last z) (hz.radical h) (regular hs) (hz.row h hs) hb hu hv

end Heat.Helmholtz.Roots
