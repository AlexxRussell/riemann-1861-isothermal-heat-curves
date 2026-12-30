module

public import Heat.Helmholtz.SingularRadial

@[expose] public section

/-! The common curvature and the affine part of the normal obey the same scalar transport equation. -/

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
  {ρ τ : germs p}

variable {L : Vec p → germs p}

lemma Radial.compatible (hr : Radial X ρ L) (hW : normal X ⬝ᵥ W = 0) (U V : Vec p) :
    (walk U ρ - L U * ρ)*(V ⬝ᵥ W) = (walk V ρ - L V * ρ)*(U ⬝ᵥ W) := by
  have he := congrArg (fun Z => Z ⬝ᵥ W) (Umbilic.transport_comm U V (normal X))
  rw [hr V,hr U,transport_add,transport_add,transport_smul,transport_smul,transport_smul,
    transport_smul,hr V,hr U,hr (D U V - D V U)] at he
  simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,hW] at he
  linear_combination he

lemma Radial.curvature (hr : Radial X ρ L) (h : System M X) (U : Vec p) :
    walk U ρ = L U * ρ := by
  have hn := (dotProduct_comm _ _).trans (field_normal X)
  have ht := (dotProduct_comm _ _).trans (tangent_normal X)
  have hv := hr.compatible ht X.field (tangent X)
  rw [field_tangent,mul_zero,tangent_square] at hv
  have he := (mul_eq_zero.mp hv).resolve_right
    ((width_unit h).mul (area_unit h)).ne_zero
  have hu := hr.compatible hn U X.field
  rw [he,zero_mul] at hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right (area_unit h).ne_zero)

def Follows (L : Vec p → germs p) (f : germs p) := ∀ U, walk U f = L U*f

lemma Follows.zero (hf : Follows L f) (he : evaluate p f = 0) : f = 0 := by
  apply Line.separated
  intro n
  induction n with
  | zero => exact Line.zero_jet.mpr he
  | succ n ih =>
    apply Line.succ_jet.mpr
    refine ⟨ih,fun v => ?_⟩
    rw [Recovery.diff_walk,hf]
    exact (Line.vanish p n).mul_mem_left _ ih

lemma Follows.same (hf : Follows L f) (hg : Follows L g)
    (he : evaluate p f = evaluate p g) : f = g := by
  apply sub_eq_zero.mp
  exact Follows.zero (L:=L) (by intro U; rw [walk_sub,hf,hg,mul_sub]) (by rw [map_sub,he,sub_self])

lemma Follows.scale (hf : Follows L f) (a : ℝ) : Follows L (Null.const p a * f) := by
  intro U
  rw [walk_mul,walk_const,zero_mul,zero_add,hf,mul_left_comm]

end Heat.Helmholtz.Singular
