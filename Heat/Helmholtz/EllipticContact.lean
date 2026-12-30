module

public import Heat.Helmholtz.EllipticRows

@[expose] public section

/-! The defect coefficient is fixed through order two. The phase needs only a common value and its square relation. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

open Singular (Step Lead pairA pairB)
open Recovery (strand prior level same same_mem lower_grad modI)
open Umbilic (Vec)
variable {I : Ideal (germs p)} {n d : ℕ} {Z : Vec p} {v₀ : ℂ}

lemma Touch.rad_eq (h : Touch I X Y z w) : cut I 2 (rad Y w) = cut I 2 (rad X z) := by
  simp only [rad,map_add,map_mul,h.root,h.nearC 0 0 (by decide),h.nearD 0 0 (by decide)]

lemma Touch.gap_eq (h : Touch I X Y z w) : cut I 2 (gap Y w) = cut I 2 (gap X z) := by
  simp only [gap,map_add,map_mul,h.root,h.nearV 0 0 (by decide)]

lemma Touch.denom_eq (h : Touch I X Y z w) : cut I 2 (denom Y w) = cut I 2 (denom X z) := by
  simp only [denom,map_mul,h.rad_eq,h.gap_eq]

lemma Touch.torsion_eq (h : Touch I X Y z w) :
    cut I 2 (torsion Y w) = cut I 2 (torsion X z) := by
  simp only [torsion,dz,scaleA,scaleB,coefA,coefB,map_mul,map_sub,map_add,h.root,h.rad_eq,
    h.gap_eq,h.nearC 1 0 (by decide),h.nearC 0 1 (by decide),h.nearD 1 0 (by decide),h.nearD 0 1 (by decide),
    h.nearD 0 0 (by decide),h.nearU 1 0 (by decide),h.nearU 0 1 (by decide),h.nearV 1 0 (by decide),
    h.nearV 0 1 (by decide)]

lemma Touch.defect_eq (h : Touch I X Y z w) (hx : Branch X z) (hy : Branch Y w)
    (hs : System M X) (ht : System M Y) : cut I 2 (defect Y w) = cut I 2 (defect X z) := by
  apply ((hx.denom_unit hs).map (cut I 2)).mul_left_cancel
  rw [← h.denom_eq,← map_mul,hy.defect_eq ht,h.torsion_eq,h.denom_eq,← map_mul,hx.defect_eq hs]

lemma Resonant.phase_unit (h : Resonant X z) (hs : System M X) : IsUnit (phase X z) := by
  have hu : IsUnit (phase X z * phase X z) := by
    rw [← sq,h.phase_sq]
    exact (h.nonzero hs).neg
  exact isUnit_of_mul_isUnit_left hu

lemma Touch.phase_eq (h : Touch I X Y z w) (hx : Resonant X z) (hy : Resonant Y w)
    (hs : System M X) (he : ev p (phase Y w) = ev p (phase X z)) :
    cut I 2 (phase Y w) = cut I 2 (phase X z) := by
  apply cut_sqrt (hx.phase_unit hs) he
  rw [hx.phase_sq,hy.phase_sq,map_neg (cut I 2),map_neg (cut I 2),h.rad_eq]

end Heat.Helmholtz.Elliptic
