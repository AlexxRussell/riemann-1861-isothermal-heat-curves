module

public import Heat.Helmholtz.SingularBranch

@[expose] public section

/-! Leading vertical coefficients of the spatial derivatives of an identity on two analytic germs. -/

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

def Lead (V : Vec p) (n : ℕ) (i : Fin 3) (f g : germs p) (r : ℝ) :=
  ∀ t : germs p, level V n (Line.grad (t*(g-f)) i) = evaluate p t * r

lemma Lead.zero (h : Lead V n i f g r) (hf : f = 0) (hg : g = 0) : r = 0 := by
  have hh := h 1
  simp only [hf,hg,sub_self,mul_zero,Line.grad,Line.diff_zero,map_zero,map_one,one_mul] at hh
  exact hh.symm

lemma Lead.sub (hf : Lead V n i a b r) (hg : Lead V n i c d s) :
    Lead V n i (a-c) (b-d) (r-s) := by
  intro t
  rw [show b-d-(a-c) = (b-a)-(d-c) by ring,mul_sub,grad_sub,Pi.sub_apply,map_sub,
    hf t,hg t,mul_sub]

lemma Lead.add (hf : Lead V n i a b r) (hg : Lead V n i c d s) :
    Lead V n i (a+c) (b+d) (r+s) := by
  intro t
  rw [show b+d-(a+c) = (b-a)+(d-c) by ring,mul_add,grad_add,Pi.add_apply,map_add,
    hf t,hg t,mul_add]

lemma Lead.sum {ι : Type*} [Fintype ι] {F G : ι → germs p} {q : ι → ℝ}
    (h : ∀ j, Lead V n i (F j) (G j) (q j)) :
    Lead V n i (∑ j, F j) (∑ j, G j) (∑ j, q j) := by
  intro t
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Recovery.grad_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h j t

lemma Lead.const (h : modI (Recovery.jet (strand V n) 1) b = modI (Recovery.jet (strand V n) 1) a) :
    Lead V n i a b 0 := by
  intro t
  rw [mul_zero]
  exact level_eq (lower_grad ((Recovery.jet _ _).mul_mem_left t (same_mem h)) i)

lemma Lead.scale (hf : Lead V n i a b r)
    (hg : modI (Recovery.jet (strand V n) 1) d = modI (Recovery.jet (strand V n) 1) c) :
    Lead V n i (c*a) (d*b) (evaluate p c * r) := by
  intro t
  rw [show t*(d*b-c*a) = t*b*(d-c)+t*c*(b-a) by ring,grad_add,Pi.add_apply,map_add,
    Lead.const (i:=i) hg (t*b),mul_zero,zero_add,hf (t*c),map_mul,mul_assoc]

lemma Lead.right (hf : Lead V n i a b r)
    (hg : modI (Recovery.jet (strand V n) 1) d = modI (Recovery.jet (strand V n) 1) c) :
    Lead V n i (a*c) (b*d) (r * evaluate p c) := by
  rw [mul_comm a,mul_comm b,mul_comm r]
  exact hf.scale hg

lemma lead_Hess (h : b-a ∈ Recovery.jet (strand V n) 2) (h' : b-a ∈ Recovery.jet (prior V n) 3)
    (i j k : Fin 3) :
    Lead V n i (Line.grad (Line.grad a k) j) (Line.grad (Line.grad b k) j)
      (cube V n (b-a) i j k) := by
  intro t
  rw [← Pi.sub_apply,← grad_sub,← Pi.sub_apply,← grad_sub]
  exact Recovery.start_grad i (lower_grad (lower_grad h k) j)
    (lower_grad (lower_grad (lower_grad h' k) j) i) t

end Heat.Helmholtz.Singular
