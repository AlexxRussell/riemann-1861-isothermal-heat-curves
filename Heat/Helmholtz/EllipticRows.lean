module

public import Heat.Helmholtz.EllipticJet

@[expose] public section

/-! A three-jet of the label coefficients gives spatial two-jets of every first label derivative. -/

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

open Recovery (Tracks Coeff)

def Near (I : Ideal (germs p)) (F G : Rows p) :=
  ∀ i j, i+j ≤ 1 → cut I 2 (row G i j) = cut I 2 (row F i j)

def shift (F : Rows p) (i j : ℕ) : Rows p := fun m n => F (i+m) (j+n)

lemma track_shift {F : Rows p} (hf : Tracks a b F) (i j : ℕ) : Tracks a b (shift F i j) := by
  intro a b l
  simpa only [shift,Nat.add_assoc] using hf (i+a) (j+b) l

lemma near {F J : Rows p} (h : Step M X Y Z n)
    (hf : Tracks X.a X.b F) (hg : Tracks Y.a Y.b J)
    (he : Coeff (strand Z n) 3 (J-F)) : Near (strand Z n) F J := by
  intro i j hij
  have hc : Coeff (strand Z n) 2 (shift J i j-shift F i j) :=
    fun a b hab => he (i+a) (j+b) (by omega)
  have ht := (((track_shift hf i j).compare (track_shift hg i j) h.ordinary.first
    h.ordinary.last).depth hc).value
  exact cut_real (same ht)

structure Touch (I : Ideal (germs p)) (X Y : Model p) (z w : Q p) : Prop where
  root : cut I 2 w = cut I 2 z
  nearC : Near I X.C Y.C
  nearD : Near I X.D Y.D
  nearU : Near I X.U Y.U
  nearV : Near I X.V Y.V
  fst : ∀ i, cut I 1 (ga Y i) = cut I 1 (ga X i)
  snd : ∀ i, cut I 1 (gb Y i) = cut I 1 (gb X i)

lemma touch (h : Step M X Y Z n) (hx : Branch X z) (hy : Branch Y w)
    (he : ev p w = ev p z) : Touch (strand Z n) X Y z w := by
  have hu := near h h.left.trackU h.right.trackU h.label.slope
  have hv := near h h.left.trackV h.right.trackV h.label.cross
  refine ⟨cut_root hx hy he (hu 0 0 (by decide)) (hv 0 0 (by decide)),
    near h h.left.trackC h.right.trackC h.label.first,near h h.left.trackD h.right.trackD
      h.label.mixed,hu,hv,?_,?_⟩
  · exact cut_grad (cut_real (same h.ordinary.first))
  exact cut_grad (cut_real (same h.ordinary.last))

end Heat.Helmholtz.Elliptic
