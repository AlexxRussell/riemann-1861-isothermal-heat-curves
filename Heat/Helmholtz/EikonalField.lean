module

public import Heat.Helmholtz.EikonalBasic

@[expose] public section

/-! The root, phase, normalization and their first label derivatives are basic. -/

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

variable {Y₀ : V p}

lemma Branch.root_basic (h : Branch X z) (hs : System M X) : Basic X z :=
  Basic.span (h.grad hs)

lemma Branch.rad_basic (h : Branch X z) (hs : System M X) : Basic X (rad X z) :=
  Basic.span (h.rad_grad hs)

lemma Branch.slope_basic (h : Branch X z) (hs : System M X) : Basic X (slope X z) := by
  have hg := (Basic.two X).mul ((h.root_basic hs).add (Basic.row hs.trackV 0 0))
  apply hg.cancel h.simple
  change Basic X (gap X z*slope X z)
  rw [h.slope_eq]
  exact ((Basic.row hs.trackU 1 0).add
    (((Basic.two X).mul (h.root_basic hs)).mul (Basic.row hs.trackV 1 0))).neg

lemma Branch.width_basic (h : Branch X z) (hs : System M X) : Basic X (widthA X z) :=
  ((Basic.row hs.trackC 1 0).add
    (((Basic.two X).mul (h.root_basic hs)).mul (Basic.row hs.trackD 1 0))).add
    (((Basic.two X).mul (Basic.row hs.trackD 0 0)).mul (h.slope_basic hs))

lemma Gauge.basic (h : Gauge X z f) (hs : System M X) : Basic X f := by
  obtain ⟨_,_,hg⟩ := h.grad_norm hs
  exact Basic.span hg

lemma Gauge.scaled_basic (h : Gauge X z f) (hs : System M X)
    (hm : 2*m = -f^3*widthA X z) : Basic X m := by
  have hf := h.basic hs
  apply Basic.half
  rw [hm,pow_succ,sq]
  exact ((hf.mul hf).mul hf).neg.mul (h.width_basic hs)

lemma Resonant.turn_eq_slope (h : Resonant X z) :
    turn X z = -gap X z*slope X z := by
  have hh := h.flat
  have hk := h.turn_eq
  have hs := h.slope_eq
  unfold coupling other at hh
  unfold dz at hk
  have he : turn X z = coefA X z := by
    apply h.simple.mul_left_cancel
    rw [hk]
    unfold gap
    linear_combination -hh
  rw [he,neg_mul,hs,neg_neg]

lemma delta_real (a : germs p) : delta (emb p a) = emb p (Line.lap a) := by
  simp only [delta,divg,G_emb,Recovery.trace_sum,map_sum]

lemma delta_basic (hs : System M X) :
    Basic X (divg (ga X)) ∧ Basic X (divg (gb X)) := by
  have ht (r s : ℝ) : Umbilic.walk X.field (Null.const p r * X.a + Null.const p s * X.b) = 0 := by
    rw [Umbilic.walk_add,Umbilic.walk_mul,Umbilic.walk_mul,Umbilic.walk_const,
      Umbilic.walk_const,Singular.kill_a,Singular.kill_b]
    ring
  change Basic X (delta (emb p X.a)) ∧ Basic X (delta (emb p X.b))
  rw [delta_real,delta_real,hs.lapA,hs.lapB]
  exact ⟨Basic.embedded (ht _ _),Basic.embedded (ht _ _)⟩

lemma nv_gb (hs : System M X) (z : Q p) :
    nv X z ⬝ᵥ gb X = row X.D 0 0 + (row X.V 0 0+z)*time X := by
  simp only [nv,add_dotProduct,smul_dotProduct,smul_eq_mul,ga,gb,G_real,real_dot,hs.frame.mixed,
    hs.frame.last,row,time,map_add,map_mul]
  ring

end Heat.Helmholtz.Elliptic
