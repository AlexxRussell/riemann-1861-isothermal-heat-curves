module

public import Heat.Helmholtz.SingularHomothety

@[expose] public section

/-! A plane or point label gives another normalized submersion with the very same vertical direction. -/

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

structure Panel (M : Law) (X : Model p) (m : germs p) (κ : ℝ) : Prop where
  system : System M X
  singularity : singular X
  kind : Axis m κ
  parallel : ∃ g : germs p, IsUnit g ∧ normal X = g • Line.grad m

lemma panel (hs : System M X) (hx : singular X) (hc : IsRound X (corrected X)) :
    ∃ m κ, Panel M X m κ := by
  obtain ⟨m,g,κ,ha,hg,he⟩ := axis hs hx hc
  exact ⟨m,κ,hs,hx,ha,g,hg,he⟩

lemma Panel.split (k : Panel M X m κ) :
    ∃ g : germs p, IsUnit g ∧ X.field = g • (Line.grad m ⨯₃ Line.grad X.b) := by
  obtain ⟨g,hg,he⟩ := k.parallel
  refine ⟨g,hg,?_⟩
  rw [field_formula,he,map_smul,LinearMap.smul_apply]

lemma Panel.unit (k : Panel M X m κ) : IsUnit (speed m) := by
  obtain ⟨g,_,he⟩ := k.parallel
  have hw := width_unit k.system
  rw [width,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hw
  exact (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hw))

lemma Panel.kill (k : Panel M X m κ) : walk X.field m = 0 := by
  obtain ⟨g,hg,he⟩ := k.parallel
  have hw := field_normal X
  rw [he,dotProduct_smul,smul_eq_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left hg.ne_zero

lemma Panel.speed (k : Panel M X m κ) : walk X.field (speed m) = 0 := by
  rw [k.kind.speed_diff,k.kill,mul_zero]

lemma Panel.stationary (k : Panel M X m κ) (hg : IsUnit g) (he : normal X = g • Line.grad m) :
    walk X.field g = 0 := by
  have hw := kill_width k.system k.singularity
  rw [width,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hw
  change walk X.field (g * (g * Umbilic.speed m)) = 0 at hw
  rw [walk_mul,walk_mul,k.speed] at hw
  apply (mul_eq_zero.mp (show (2*g*Umbilic.speed m) * walk X.field g = 0 from ?_)).resolve_left
    (mul_ne_zero (mul_ne_zero (Umbilic.two_ne p) hg.ne_zero) k.unit.ne_zero)
  linear_combination hw

lemma Panel.mixed (k : Panel M X m κ) :
    walk X.field (walk (Line.grad m) X.b) = 0 := by
  obtain ⟨g,hg,he⟩ := k.parallel
  have hw := kill_mix k.system
  rw [mix,he,smul_dotProduct,smul_eq_mul,walk_mul,k.stationary hg he,zero_mul,zero_add] at hw
  exact (mul_eq_zero.mp hw).resolve_left hg.ne_zero

lemma Panel.across (k : Panel M X m κ) :
    IsUnit ((Line.grad m ⨯₃ Line.grad X.b) ⬝ᵥ (Line.grad m ⨯₃ Line.grad X.b)) := by
  obtain ⟨g,_,he⟩ := k.split
  have hh := area_unit k.system
  rw [area,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hh)

end Heat.Helmholtz.Singular
