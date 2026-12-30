module

public import Heat.Helmholtz.SingularCenter

@[expose] public section

/-! Two choices of transverse label, a linear coordinate and the half square of the distance to a point. -/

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

lemma grad_from_walk (h : ∀ U : Vec p, walk U f = U ⬝ᵥ A) : Line.grad f = A := by
  funext i
  have he := h (Recovery.axisG p i)
  simpa only [walk,Recovery.axisG,single_one_dotProduct] using he

def affineLabel (p q : Point) := vector p q ⬝ᵥ position p
def radiusLabel (p q : Point) :=
  Null.const p (1/2) * ((position p - vector p q) ⬝ᵥ (position p - vector p q))

lemma move_vector (U : Vec p) (q : Point) : D U (vector p q) = 0 :=
  funext fun i => walk_const _ (q i)

lemma affine_grad (p q : Point) : Line.grad (affineLabel p q) = vector p q := by
  apply grad_from_walk
  intro U
  rw [affineLabel,walk_dot,move_vector,move_position,zero_dotProduct,zero_add,dotProduct_comm]

lemma radius_grad (p q : Point) : Line.grad (radiusLabel p q) = position p - vector p q := by
  apply grad_from_walk
  intro U
  rw [radiusLabel,walk_mul,walk_const,zero_mul,zero_add,walk_dot,transport_sub,move_position,
    move_vector,sub_zero,dotProduct_comm (position p - vector p q) U,← two_mul,←mul_assoc,
    show Null.const p (1/2) * 2 = 1 by
      simpa only [map_mul,map_ofNat,map_one] using
        congrArg (Null.const p) (show (1:ℝ)/2*2 = 1 by norm_num),one_mul]

def Axis (m : germs p) (κ : ℝ) :=
  (κ = 0 ∧ ∃ q, m = affineLabel p q) ∨ (κ = 1 ∧ ∃ q, m = radiusLabel p q)

lemma Axis.derivative (h : Axis m κ) (U : Vec p) :
    D U (Line.grad m) = Null.const p κ • U := by
  rcases h with ⟨rfl,q,rfl⟩|⟨rfl,q,rfl⟩
  · rw [affine_grad,move_vector,map_zero,zero_smul]
  rw [radius_grad,transport_sub,move_position,move_vector,sub_zero,map_one,one_smul]

lemma axis (hs : System M X) (hx : singular X) (hc : IsRound X (corrected X)) :
    ∃ (m g : germs p) (κ : ℝ), Axis m κ ∧ IsUnit g ∧ normal X = g • Line.grad m := by
  obtain ⟨ρ,τ,hk⟩ := shape hs hc
  obtain ⟨L,hr⟩ := radial hk hs hx hc
  obtain ⟨g,r,q,hg,he⟩ := hr.affine hs
  have hu : IsUnit g := Recovery.unit (hg.symm ▸ one_ne_zero)
  by_cases hz : r = 0
  · refine ⟨affineLabel p q,g,0,Or.inl ⟨rfl,q,rfl⟩,hu,?_⟩
    rw [he,hz,map_zero,zero_smul,add_zero,affine_grad]
  let Q : Point := fun i => -(q i / r)
  refine ⟨radiusLabel p Q,g * Null.const p r,1,Or.inr ⟨rfl,Q,rfl⟩,
    hu.mul ((isUnit_iff_ne_zero.mpr hz).map _),?_⟩
  rw [he,radius_grad,mul_smul]
  apply congrArg (g • ·)
  funext i
  have hq : Null.const p r * vector p Q i = -vector p q i := by
    rw [vector,vector,←map_mul,←map_neg]
    exact congrArg (Null.const p) (by dsimp [Q]; field_simp)
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,mul_sub,hq]
  ring

end Heat.Helmholtz.Singular
