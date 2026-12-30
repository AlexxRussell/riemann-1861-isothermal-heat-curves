module

public import Heat.Helmholtz.SingularClass

@[expose] public section

/-! Each affine mode has two basic gradient coefficients in the common orthogonal frame. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ m l h z : germs p} {q : Point} {κ : ℝ}

def direction (a b : germs p) := Line.grad a ⨯₃ Line.grad b

structure Components (m h f u v : germs p) : Prop where
  grad : Line.grad f = u • Line.grad m + v • Line.grad h
  left : walk (direction m h) u = 0
  right : walk (direction m h) v = 0

lemma direction_left (m h : germs p) : walk (direction m h) m = 0 := by
  rw [walk,direction,dotProduct_comm,dot_self_cross]

lemma direction_right (m h : germs p) : walk (direction m h) h = 0 := by
  rw [walk,direction,dotProduct_comm,dot_cross_self]

lemma components (hf : AffineOver m h f) (hu : IsUnit (Umbilic.speed m)) :
    ∃ u v, Components m h f u v := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  obtain ⟨u,he⟩ := ha
  have hb' := hb.walk _ (direction_left m h)
  obtain ⟨v,he'⟩ := hb
  refine ⟨u+h*v,b,?_,?_,hb'⟩
  · rw [grad_add,grad_mul,he,he',add_smul,mul_smul,add_assoc]
  rw [walk_add,walk_mul,direction_right,(parallel_factor hu he).walk _ (direction_left m h),
    (parallel_factor hu he').walk _ (direction_left m h)]
  ring

lemma Components.basic (hf : Components m h f u v) : walk (direction m h) f = 0 := by
  have he := direction_left m h
  have he' := direction_right m h
  rw [walk] at he he'
  rw [walk,hf.grad,dotProduct_add,dotProduct_smul,dotProduct_smul,he,he']
  simp

lemma Components.pair (hf : Components m h f u v) (hg : Components m h g w z) :
    direction f g = (u*z-v*w) • direction m h := by
  simp only [direction,hf.grad,hg.grad,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,cross_self,smul_zero,zero_add,add_zero,←cross_anticomm (Line.grad m)
      (Line.grad h),smul_neg,smul_smul,sub_smul]
  rw [mul_comm w v,mul_comm z u]
  abel

end Heat.Helmholtz.Singular
