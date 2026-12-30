module

public import Heat.Helmholtz.SingularTable

@[expose] public section

/-! Vertical variation of the squared transverse gradient eliminates the second derivative in the transverse label. -/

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

open Recovery (Rows Tracks)

lemma walk_scalar (g : germs p) (U : Vec p) (f : germs p) :
    walk (g • U) f = g * walk U f := by
  rw [walk,walk,smul_dotProduct,smul_eq_mul]

lemma Panel.basic_radial (k : Panel M X m κ) (hf : walk X.field f = 0) :
    walk X.field (walk (Line.grad m) f) = 0 := by
  obtain ⟨g,hg,he⟩ := k.parallel
  have hw := basic_normal k.system k.singularity hf
  rw [he,walk_scalar,walk_mul,k.stationary hg he,
    zero_mul,zero_add] at hw
  exact (mul_eq_zero.mp hw).resolve_left hg.ne_zero

lemma Panel.basic_lap_a (k : Panel M X m κ) : walk X.field (Line.lap X.a) = 0 := by
  rw [k.system.lapA,walk_add,walk_mul,walk_mul,walk_const,walk_const,kill_a,kill_b]
  ring

lemma Panel.basic_lap_b (k : Panel M X m κ) : walk X.field (Line.lap X.b) = 0 := by
  rw [k.system.lapB,walk_add,walk_mul,walk_mul,walk_const,walk_const,kill_a,kill_b]
  ring

lemma Panel.affine (k : Panel M X m κ) (hf : walk X.field f = 0)
    (hl : walk X.field (Line.lap f) = 0) : AffineOver m X.b f := by
  obtain ⟨F,hF,rfl⟩ := k.rows hf
  have ht (i j : ℕ) : walk X.field (F i j) = 0 := by
    rw [hF.walk,k.kill,kill_b]
    ring
  apply track_affine hF
  have hb : walk X.field (Line.lap m) = 0 := by rw [k.kind.lap,walk_const]
  have hm := k.system.rate.ne_zero
  change walk X.field (Umbilic.speed X.b) ≠ 0 at hm
  rw [track_lap hF] at hl
  simp only [walk_add,walk_mul,ht,hb,k.speed,k.mixed,k.basic_lap_b,walk_two,zero_mul,mul_zero,
    add_zero,zero_add] at hl
  exact (mul_eq_zero.mp hl).resolve_right hm

lemma Panel.affine_a (k : Panel M X m κ) : AffineOver m X.b X.a :=
  k.affine (kill_a _) k.basic_lap_a

lemma Panel.affine_radial (k : Panel M X m κ) :
    AffineOver m X.b (walk (Line.grad m) X.b) := by
  apply k.affine k.mixed
  rw [k.kind.commutator,walk_add,k.basic_radial k.basic_lap_b,walk_mul,k.basic_lap_b,
    walk_mul,walk_two,walk_const]
  ring

end Heat.Helmholtz.Singular
