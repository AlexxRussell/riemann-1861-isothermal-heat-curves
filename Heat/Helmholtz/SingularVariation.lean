module

public import Heat.Helmholtz.SingularAngular

@[expose] public section

/-! The transverse gradient varies along the common level curves after the change of coordinate. -/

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

lemma Gauge.change (g : Gauge m b h) : ∃ v : germs p, Along m v ∧ IsUnit v ∧
    Line.grad m ⨯₃ Line.grad h = v • (Line.grad m ⨯₃ Line.grad b) := by
  obtain ⟨u,v,⟨w,hu⟩,hv,hv',he⟩ := g.affine
  refine ⟨v,hv,hv',?_⟩
  obtain ⟨z,hz⟩ := hv
  rw [he,grad_add,grad_mul,hu,hz]
  simp only [map_add,map_smul,cross_self,smul_zero,zero_add]

lemma speed_formula (hf : walk (Line.grad m) h = 0)
    (he : Line.grad m ⨯₃ Line.grad h = v • (Line.grad m ⨯₃ Line.grad b)) :
    Umbilic.speed m*Umbilic.speed h =
      v*(v*(Umbilic.speed m*Umbilic.speed b - walk (Line.grad m) b*walk (Line.grad m) b)) := by
  have ht := congrArg (fun W => W ⬝ᵥ W) he
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,cross_dot_cross,
    dotProduct_comm (Line.grad b) (Line.grad m),
    show Line.grad m ⬝ᵥ Line.grad h = 0 from hf,zero_mul,sub_zero] at ht
  exact ht

lemma Panel.rate (k : Panel M X m κ) (g : Gauge m X.b h) :
    IsUnit (walk (Line.grad m ⨯₃ Line.grad h) (Umbilic.speed h)) := by
  obtain ⟨v,hv,hv',he⟩ := g.change
  have ht := congrArg (walk X.field) (speed_formula g.flat he)
  simp only [walk_mul,walk_sub,hv.walk X.field k.kill,k.speed,k.mixed,zero_mul,mul_zero,
    add_zero,zero_add,sub_zero] at ht
  have hu : IsUnit (v*(v*(Umbilic.speed m*walk X.field (Umbilic.speed X.b)))) :=
    hv'.mul (hv'.mul (k.unit.mul k.system.rate))
  rw [←ht] at hu
  obtain ⟨u,_,hw⟩ := k.split
  have hi := isUnit_of_mul_isUnit_right hu
  rw [hw,walk_scalar] at hi
  rw [he,walk_scalar]
  exact hv'.mul (isUnit_of_mul_isUnit_right hi)

structure Angular (m h : germs p) (κ r s : ℝ) : Prop where
  axis : Axis m κ
  regular : IsUnit (Umbilic.speed m)
  independent : Separate m h
  invariant : walk (Line.grad m) h = 0
  equation : Umbilic.speed m*Line.lap h = Null.const p r + Null.const p s*h
  rate : IsUnit (walk (Line.grad m ⨯₃ Line.grad h) (Umbilic.speed h))

lemma Panel.angular (k : Panel M X m κ) :
    ∃ h r s, Gauge m X.b h ∧ Angular m h κ r s := by
  obtain ⟨h,g⟩ := k.change
  obtain ⟨r,s,he⟩ := k.equation g
  exact ⟨_,_,_,g,k.kind,k.unit,k.separate g,g.flat,he,k.rate g⟩

end Heat.Helmholtz.Singular
