module

public import Heat.Helmholtz.RayOpen

@[expose] public section

/-! The chart test and the Helmholtz constraints commute with every differential specialization. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

variable {D : Source p} {φ : Transfer s o}
  {U : Fin 3 → germs o} {a b c : germs o} {T : Coordinate n → germs o}

lemma send_transport {R S : ∀ x, Fin 3 → germs (p x)} {U V : Fin 3 → germs o}
    (h : ∀ i, Send φ (fun x => R x i) (U i))
    (k : ∀ i, Send φ (fun x => S x i) (V i)) (i : Fin 3) :
    Send φ (fun x => Umbilic.transport (R x) (S x) i) (Umbilic.transport U V i) :=
  send_dot (S:=fun x => Line.grad (S x i)) (V:=Line.grad (V i)) h (k i).grad

lemma send_gram (h : Send φ f a) (k : Send φ g b) :
    ∀ i, Send φ (fun x => Singular.gramVec (f x) (g x) i) (Singular.gramVec a b i) := by
  have hk {f g : Batch p} {a b : germs o} (h : Send φ f a) (k : Send φ g b) :
      Send φ (fun x => Line.grad (f x) ⬝ᵥ Line.grad (g x)) (Line.grad a ⬝ᵥ Line.grad b) := by
    rw [show (fun x => Line.grad (f x) ⬝ᵥ Line.grad (g x)) = gram f g from
      (funext (gram_value f g)).symm]
    exact h.gram k
  intro i
  fin_cases i
  · exact hk h h
  · exact hk h k
  exact hk k k

lemma send_minor (h : Send φ f a) (k : Send φ g b) :
    ∀ i, Send φ (fun x => minor (f x) (g x) i) (minor a b i) := by
  have hv := send_dir h k
  have hu := send_transport hv (send_gram h k)
  exact send_cross hu (send_transport hv hu)

lemma gate_carries (D : Source p) (n : ℕ) : Carries (state D n) (gateAt D) (gate n) := by
  intro I s o φ T h
  have hr := (show Represents φ D n T from h).rate
  have hm := (show Represents φ D n T from h).mode
  have hw := send_minor (hm 0) (hm 1)
  exact (((((((hr 0).sub (hr 1)).mul ((hr 0).sub (hr 2))).mul ((hr 1).sub (hr 2))).mul
    (send_area (hm 0) (hm 1))).mul (send_area (hm 1) (hm 2))).mul
    (send_area (hm 2) (hm 0))).mul (send_dot hw hw)

lemma Represents.eigen {y : Coordinate n → ℝ} (h : Represents φ D n T)
    (hm : ∀ j, evaluate o (T j) = y j) (i : Fin 3) :
    Line.Eigen (frequency y i) (modes T i) :=
  (h.mode i).lap.eq (((h.rate i).rate (hm _)).mul (h.mode i)) (D.eigen i)

lemma Represents.jac (h : Represents φ D n T) : Conic.jac (modes T) = 0 := by
  have hv := send_dir (h.mode 0) (h.mode 1)
  have hh := send_dot (R:=fun x => Line.grad (D.modes 2 x)) (U:=Line.grad (modes T 2))
    (h.mode 2).grad hv
  exact hh.eq (Send.zero _) (funext fun x => (jacobian_at D.modes x).symm.trans
    (congrFun D.zero x))

end Ray

end Heat.Helmholtz.Rational
