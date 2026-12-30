module

public import Heat.Helmholtz.SingularAgreement

@[expose] public section

/-! Prolonging a tangential isotropy law gives two independent equations on the leading tensor. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul transport walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}

abbrev Surface (p : Point) := Vec p → Vec p → germs p

def IsRound (X : Model p) (h : Surface p) :=
  h (tangent X) (tangent X) - (normal X ⬝ᵥ normal X)*h X.field X.field = 0 ∧
  h (tangent X) X.field + h X.field (tangent X) = 0

def Prolong (V : Vec p) (n : ℕ) (h k : Surface p) (R : Cube) :=
  ∀ (i : Fin 3) {A B U W : Vec p}, Match (strand V n) A B → Match (strand V n) U W →
    Lead V n i (h A U) (k B W) (bil (R i) (seed A) (seed U))

lemma H_eq (f : germs p) (X Y : Vec p) :
    H f X Y = ∑ j, ∑ k, X j * (Line.grad (Line.grad f k) j * Y k) := by
  simp only [H,Umbilic.transport,walk,dotProduct,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

lemma prolong_H (h : b-a ∈ Recovery.jet (strand V n) 2)
    (h' : b-a ∈ Recovery.jet (prior V n) 3) :
    Prolong V n (H a) (H b) (cube V n (b-a)) := by
  intro i A B U W hA hU
  rw [H_eq,H_eq,bil_sum]
  exact Lead.sum fun j => Lead.sum fun k => ((lead_Hess h h' i j k).right (hU k)).scale (hA j)

variable {L K L' K' : Surface p}

lemma Prolong.sub (h : Prolong V n L K R) (h' : Prolong V n L' K' S) :
    Prolong V n (L-L') (K-K') (R-S) := by
  intro i A B U W hA hU
  have he := (h i hA hU).sub (h' i hA hU)
  simp only [Pi.sub_apply,bil_sum,sub_mul,mul_sub,Finset.sum_sub_distrib] at he ⊢
  exact he

lemma Prolong.smul (h : Prolong V n L K R) (hk : cmp (strand V n) b = cmp (strand V n) a) :
    Prolong V n (a • L) (b • K) (evaluate p a • R) := by
  intro i A B U W hA hU
  have he := (h i hA hU).scale hk
  simp only [Pi.smul_apply,bil_sum,smul_eq_mul,mul_assoc,Finset.mul_sum,mul_left_comm (evaluate p a)] at he ⊢
  exact he

lemma Prolong.round (h : Prolong V n L K R) (hx : IsRound X L) (hy : IsRound Y K)
    (hc : Contact (strand V n) X Y) (i : Fin 3) :
    round (seed (normal X)) (seed (Line.grad X.b)) (R i) := by
  have ht := hc.tangent
  have hf := hc.field
  have ha := ((h i ht ht).sub ((h i hf hf).scale (hc.normal.dot hc.normal))).zero hx.1 hy.1
  have hb := ((h i ht hf).add (h i hf ht)).zero hx.2 hy.2
  rw [seed_tangent,seed_field,seed_dot] at ha
  rw [seed_tangent,seed_field] at hb
  exact ⟨ha,hb⟩

end Heat.Helmholtz.Singular
