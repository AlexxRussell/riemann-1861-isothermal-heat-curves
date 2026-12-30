module

public import Heat.Helmholtz.SingularAffine
public import Heat.Helmholtz.SingularProfiles

@[expose] public section

/-! Radial germs are closed under radial differentiation and under the full spatial Laplacian. -/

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

lemma Along.walk (h : Along m f) (V : Vec p) (hv : Umbilic.walk V m = 0) :
    Umbilic.walk V f = 0 := by
  obtain ⟨u,hu⟩ := h
  rw [Umbilic.walk,hu,dotProduct_smul,smul_eq_mul,show V ⬝ᵥ Line.grad m = 0 from hv,mul_zero]

lemma parallel_factor (hu : IsUnit (Umbilic.speed m)) (he : Line.grad f = g • Line.grad m) :
    Along m g := by
  obtain ⟨l,hl⟩ := hu.exists_left_inv
  refine ⟨l * walk (Line.grad m) g,grad_from_walk ?_⟩
  intro U
  have hw := H_symm f U (Line.grad m)
  have hh := H_symm m U (Line.grad m)
  simp only [H,he,transport_smul,add_dotProduct,smul_dotProduct,smul_eq_mul] at hw hh
  rw [hh,add_left_inj,dotProduct_comm (Line.grad m) U] at hw
  rw [dotProduct_smul,smul_eq_mul,mul_assoc,←hw,mul_left_comm]
  change walk U g = walk U g * (l * Umbilic.speed m)
  rw [hl,mul_one]

lemma Along.radial (h : Along m f) (ha : Axis m κ) (hu : IsUnit (Umbilic.speed m)) :
    Along m (Umbilic.walk (Line.grad m) f) := by
  obtain ⟨u,he⟩ := h
  rw [Umbilic.walk,he,dotProduct_smul,smul_eq_mul]
  exact (parallel_factor hu he).mul ha.speed_along

lemma Along.lap (h : Along m f) (ha : Axis m κ) (hu : IsUnit (Umbilic.speed m)) :
    Along m (Line.lap f) := by
  obtain ⟨u,he⟩ := h
  rw [←Recovery.div_gradient,he,Recovery.div_smul,Recovery.div_gradient,ha.lap]
  have hf := parallel_factor hu he
  exact (hf.radial ha hu).add (hf.mul (Along.const m _))

lemma Along.constant (h : Along m f) (hu : IsUnit (Umbilic.speed m))
    (he : Umbilic.walk (Line.grad m) f = 0) : f = Null.const p (evaluate p f) := by
  obtain ⟨u,he'⟩ := h
  rw [Umbilic.walk,he',dotProduct_smul,smul_eq_mul] at he
  have hz : u = 0 := (mul_eq_zero.mp he).resolve_right hu.ne_zero
  rw [hz,zero_smul] at he'
  apply Follows.same (L:=fun _ => 0)
  · intro V
    rw [Umbilic.walk,he',dotProduct_zero,zero_mul]
  · intro V
    rw [walk_const,zero_mul]
  rw [Line.evaluate_const]

end Heat.Helmholtz.Singular
