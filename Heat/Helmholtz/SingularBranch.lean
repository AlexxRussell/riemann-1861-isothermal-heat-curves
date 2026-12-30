module

public import Heat.Helmholtz.SingularRows

@[expose] public section

/-! Rank-one detection by two successive anisotropy tests. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Cube Harmonic Kernel metric_formula)

variable {R S : Cube} {n b₀ x y z : Point}

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul transport walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
open Recovery (Model Law System linear traced RowsHold)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}

lemma last_rad (h : Kernel X R S) (hr : R-pivot X • S = 0) :
    rad S (seed (normal X)) := by
  intro i j
  have hf := linear_rows h.mixed i j
  rw [sub_eq_zero.mp hr,Pi.smul_apply,Pi.smul_apply,dotProduct_smul,smul_eq_mul,
    seed_double,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hf
  rw [seed_normal,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination hf

lemma last_trace (h : Kernel X R S) (hr : R-pivot X • S = 0) (i : Fin 3) :
    contract (last X) S i = 0 := by
  have hf := traced_rows h.mixed i
  have hg := contract_diff (derivative (Line.grad X.b)) R S (pivot X) i
  rw [hr,show contract (derivative (Line.grad X.b)) 0 i = 0 by simp [contract]] at hg
  rw [derivative_double,contract_sub,contract_add,contract_smul,contract_smul] at hf
  simp only [last,first,contract_sub,contract_smul]
  linear_combination hf + hg

lemma seed_cross (X Y : Vec p) : seed (X ⨯₃ Y) = seed X ⨯₃ seed Y := by
  funext i
  fin_cases i <;> simp [seed,crossProduct]

lemma seed_dot (X Y : Vec p) : evaluate p (X ⬝ᵥ Y) = seed X ⬝ᵥ seed Y := by
  simp only [dotProduct,map_sum,map_mul,seed]

lemma regular (h : System M X) : size (seed (normal X)) (seed (Line.grad X.b)) ≠ 0 := by
  have hh := (h.frame.regular.map (evaluate p)).ne_zero
  rw [seed_dot,seed_cross] at hh
  unfold size trans
  simp only [seed_normal,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,cross_self,
    smul_zero,sub_zero]
  exact hh

def isotropic (X : Model p) := round (seed (normal X)) (seed (Line.grad X.b)) (first X)

def exceptional (X : Model p) := round (seed (normal X)) (seed (Line.grad X.b)) (last X)

theorem injective (h : System M X) (hx : singular X)
    (h₁ : ¬ isotropic X) (h₂ : ¬ exceptional X) : Recovery.Injective X := by
  intro R S hk
  have hr := anisotropic (harm_sub hk.first hk.last (pivot X)) (first_rad hx hk)
    (regular h) h₁ (first_trace hx hk)
  have hs := anisotropic hk.last (last_rad hk hr) (regular h) h₂ (last_trace hk hr)
  rw [hs,smul_zero,sub_zero] at hr
  exact ⟨hr,hs⟩

end Heat.Helmholtz.Singular
