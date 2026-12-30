module

public import Heat.Helmholtz.SingularLead

@[expose] public section

/-! The normal and its tangent frame agree to first order when two second jets agree. -/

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

abbrev cmp (I : Ideal (germs p)) := modI (Recovery.jet I 1)

def Match (I : Ideal (germs p)) (A B : Vec p) := ∀ j, cmp I (B j) = cmp I (A j)

lemma Match.grad (h : b-a ∈ Recovery.jet I 2) : Match I (Line.grad a) (Line.grad b) := by
  intro j
  have hh := lower_grad h j
  rw [grad_sub,Pi.sub_apply] at hh
  exact same hh

lemma Match.sub (h : Match I A B) (k : Match I U W) : Match I (A-U) (B-W) := by
  intro j
  rw [Pi.sub_apply, Pi.sub_apply,map_sub,map_sub,h j,k j]

lemma Match.smul (h : Match I A B) (he : cmp I b = cmp I a) : Match I (a • A) (b • B) := by
  intro j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul,he,h j]

lemma Match.dot (h : Match I A B) (k : Match I U W) :
    cmp I (B ⬝ᵥ W) = cmp I (A ⬝ᵥ U) := by
  simp only [dotProduct,map_sum,map_mul,h _,k _]

lemma Match.cross (h : Match I A B) (k : Match I U W) : Match I (A ⨯₃ U) (B ⨯₃ W) := by
  intro j
  fin_cases j <;> simp [crossProduct,h _,k _]

def tangent (X : Model p) : Vec p :=
  (normal X ⬝ᵥ normal X) • Line.grad X.b - (normal X ⬝ᵥ Line.grad X.b) • normal X

lemma seed_tangent (X : Model p) :
    seed (tangent X) = horiz (seed (normal X)) (seed (Line.grad X.b)) := by
  rw [tangent,seed_sub,seed_smul,seed_smul,seed_dot,seed_dot]
  rfl

lemma seed_field (X : Model p) :
    seed X.field = trans (seed (normal X)) (seed (Line.grad X.b)) := by
  simp only [Model.field,seed_cross,trans,seed_normal,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,cross_self,smul_zero,sub_zero]

structure Contact (I : Ideal (germs p)) (X Y : Model p) : Prop where
  first : Match I (Line.grad X.a) (Line.grad Y.a)
  last : Match I (Line.grad X.b) (Line.grad Y.b)
  value : cmp I (Y.V 0 0) = cmp I (X.V 0 0)
  slope : Match I (Line.grad (X.V 0 0)) (Line.grad (Y.V 0 0))

lemma contact (hx : System M X) (hy : System M Y) (h : Spatial I 2 X Y)
    (hL : Agreement I 3 X Y) : Contact I X Y := by
  have hv : Y.V 0 0 - X.V 0 0 ∈ Recovery.jet I 2 :=
    ((hx.trackV.compare hy.trackV h.first h.last).depth
      (hL.cross.le (by decide))).value
  exact ⟨Match.grad h.first,Match.grad h.last,same (down hv),Match.grad hv⟩

lemma Contact.normal (h : Contact I X Y) : Match I (normal X) (normal Y) :=
  h.first.sub (h.last.smul h.value)

lemma Contact.tangent (h : Contact I X Y) : Match I (tangent X) (tangent Y) :=
  (h.last.smul (h.normal.dot h.normal)).sub (h.normal.smul (h.normal.dot h.last))

lemma Contact.field (h : Contact I X Y) : Match I X.field Y.field := h.first.cross h.last

end Heat.Helmholtz.Singular
