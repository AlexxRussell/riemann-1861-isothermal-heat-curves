module

public import Heat.Helmholtz.EllipticContact

@[expose] public section

/-! Both germs give the same tangent through order one. -/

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

def Close (I : Ideal (germs p)) (A B : V p) := ∀ i, cut I 1 (B i) = cut I 1 (A i)

lemma Close.dot (hA : Close I A B) (hC : Close I C D) :
    cut I 1 (B ⬝ᵥ D) = cut I 1 (A ⬝ᵥ C) := by
  simp only [dotProduct,map_sum,map_mul,hA _,hC _]

lemma Close.smul (h : Close I A B) (he : cut I 1 g = cut I 1 f) :
    Close I (f • A) (g • B) :=
  fun i => by rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul,he,h i]

lemma Close.add (hA : Close I A B) (hC : Close I C D) : Close I (A+C) (B+D) :=
  fun i => by rw [Pi.add_apply,Pi.add_apply,map_add,map_add,hA i,hC i]

lemma Close.sub (hA : Close I A B) (hC : Close I C D) : Close I (A-C) (B-D) :=
  fun i => by rw [Pi.sub_apply,Pi.sub_apply,map_sub,map_sub,hA i,hC i]

lemma Close.cross (hA : Close I A B) (hC : Close I C D) : Close I (A ⨯₃ C) (B ⨯₃ D) := by
  intro i
  fin_cases i <;> simp [crossProduct,hA _,hC _]

lemma Touch.nv_eq (h : Touch I X Y z w) : Close I (nv X z) (nv Y w) :=
  Close.add h.fst (Close.smul h.snd (cut_down h.root))

lemma Touch.pv_eq (h : Touch I X Y z w) : Close I (pv X z) (pv Y w) :=
  (Close.smul h.snd (cut_down h.rad_eq)).sub (h.nv_eq.smul (h.nv_eq.dot h.snd))

lemma Touch.ray_eq (h : Touch I X Y z w) (hx : Resonant X z) (hy : Resonant Y w)
    (hs : System M X) (he : ev p (phase Y w) = ev p (phase X z)) :
    Close I (ray X z) (ray Y w) :=
  h.pv_eq.add ((h.nv_eq.cross h.snd).smul (cut_down (h.phase_eq hx hy hs he)))

def remainder (L B : V p) (k : Q p) := (along L k+k^2*(L ⬝ᵥ B))*(L ⬝ᵥ B)

lemma Close.remainder (hL : Close I L N) (hB : Close I A B)
    (hk : cut I 2 g = cut I 2 f) :
    cut I 1 (Elliptic.remainder N B g) = cut I 1 (Elliptic.remainder L A f) := by
  simp only [Elliptic.remainder,along,map_mul,map_add,map_pow,hL.dot hB,cut_down hk,
    hL.dot (cut_grad hk)]

end Heat.Helmholtz.Elliptic
