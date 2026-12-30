module

public import Heat.Helmholtz.RecoverySeparate

@[expose] public section

/-! The contracted leading equation determines the two next rows independently from order five onward. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

variable {F G K L : Rows p}


structure Pencil (I : Ideal (germs p)) (V : Vec p) (c d u v t : germs p) : Prop where
  stable : Stable I V
  rate : IsUnit (walk V t)
  c0 : Fixed I V c
  d0 : Fixed I V d
  u0 : Fixed I V u
  v0 : Fixed I V v
  resultant : IsUnit (c^2-4*c*d*v+4*d^2*u)

def quad (c d u v t : germs p) (F G : Rows p) :=
  contract c d 0 F + t • (contract u v 1 F + contract c d 0 G) + (t*t) • contract u v 1 G

lemma Pencil.quad_at (hp : Pencil I V c d u v t) (hf : Basic I V F)
    (hg : Basic I V G) (i j : ℕ) (he : quad c d u v t F G i j ∈ I) :
    contract c d 0 F i j ∈ I ∧ (contract u v 1 F + contract c d 0 G) i j ∈ I ∧
      contract u v 1 G i j ∈ I := by
  have hz : Fixed I V 0 := fixed_const I V 0
  have ho : Fixed I V 1 := fixed_const I V 1
  exact separate hp.stable hp.rate (hf.contracts hp.c0 hp.d0 hz i j)
    ((hf.contracts hp.u0 hp.v0 ho i j).add (hg.contracts hp.c0 hp.d0 hz i j))
    (hg.contracts hp.u0 hp.v0 ho i j) he

lemma quad_eq (c d u v t : germs p) (F G : Rows p) :
    quad c d u v t F G = contract (c+t*u) (d+t*v) t (F + t • G) := by
  funext i j
  simp only [quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,contract_at]
  ring

lemma quad_top (hf : Top I (n+2) a b F) (hg : Top I (n+2) a b G) (c d u v t : germs p) :
    Top I n a b (quad c d u v t F G) := by
  rw [quad_eq]
  exact (hf.add (hg.smul t)).contracts _ _ _

theorem Pencil.fifth (hp : Pencil I V c d u v t) (hr : Regular a b)
    (hf : Basic I V F) (hg : Basic I V G)
    (hu : Top I (n+4) a b F) (hv : Top I (n+4) a b G)
    (he : quad c d u v t F G 0 0 ∈ jet I (n+3)) :
    Coeff I (n+5) F ∧ Coeff I (n+5) G := by
  have hk := ((quad_top (n := n+2) hu hv c d u v t).chain.extract hr he).coeff
  have hh (i j) (hij : i+j ≤ n+3) := hp.quad_at hf hg i j (hk i j hij)
  exact koszul hp.resultant (hu.coeff.le (by omega)) (hv.coeff.le (by omega))
    (fun i j hij => (hh i j hij).1)
    (fun i j hij => (hh i j hij).2.1)
    (fun i j hij => (hh i j hij).2.2)

end Heat.Helmholtz.Recovery
