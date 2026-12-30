module

public import Heat.Helmholtz.SingularRadialJet

@[expose] public section

/-! Change transverse coordinate by an affine transformation with variable radial coefficients to make it constant on each normal ray. -/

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

lemma Along.integrate (h : Along m f) (ha : Axis m κ) (hu : IsUnit (Umbilic.speed m)) :
    ∃ u : germs p, Along m u ∧ Umbilic.walk (Line.grad m) u = f := by
  obtain ⟨g,hg⟩ := hu.exists_left_inv
  obtain ⟨u,he⟩ := (h.mul (ha.speed_along.inverse hg)).primitive hu
  refine ⟨u,⟨_,he⟩,?_⟩
  rw [Umbilic.walk,he,dotProduct_smul,smul_eq_mul,mul_assoc]
  change f * (g*Umbilic.speed m) = f
  rw [hg,mul_one]

lemma Along.integrate_exp (h : Along m f) (ha : Axis m κ) (hu : IsUnit (Umbilic.speed m)) :
    ∃ u : germs p, Along m u ∧ IsUnit u ∧ Umbilic.walk (Line.grad m) u = u*f := by
  obtain ⟨t,⟨v,hv⟩,ht⟩ := h.integrate ha hu
  obtain ⟨u,hu',he⟩ := exponential t
  refine ⟨u,⟨u*v,by rw [he,hv,mul_smul]⟩,hu',?_⟩
  rw [Umbilic.walk,he,dotProduct_smul,smul_eq_mul]
  exact congrArg (u * ·) ht

lemma Panel.gauge (k : Panel M X m κ) :
    ∃ h u v : germs p, Along m u ∧ Along m v ∧ IsUnit v ∧ h = u + v*X.b ∧
      walk (Line.grad m) h = 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := k.affine_radial
  obtain ⟨v,hv,hv',hdv⟩ := hb.neg.integrate_exp k.kind k.unit
  obtain ⟨u,hu,hdu⟩ := (hv.mul ha).neg.integrate k.kind k.unit
  exact ⟨_,u,v,hu,hv,hv',rfl,by rw [walk_add,walk_mul,he,hdv,hdu]; ring⟩

structure Gauge (m b h : germs p) : Prop where
  affine : ∃ u v : germs p, Along m u ∧ Along m v ∧ IsUnit v ∧ h = u + v*b
  flat : walk (Line.grad m) h = 0

lemma Panel.change (k : Panel M X m κ) : ∃ h, Gauge m X.b h := by
  obtain ⟨h,u,v,hu,hv,hv',he,hf⟩ := k.gauge
  exact ⟨h,⟨u,v,hu,hv,hv',he⟩,hf⟩

lemma Gauge.inverse (g : Gauge m b h) : AffineOver m h b := by
  obtain ⟨u,v,hu,hv,hv',he⟩ := g.affine
  obtain ⟨w,hw⟩ := hv'.exists_left_inv
  have hw' := hv.inverse hw
  refine ⟨-(w*u),w,(hw'.mul hu).neg,hw',?_⟩
  rw [he,mul_add,←mul_assoc w v,hw]
  ring

lemma Gauge.independent (g : Gauge m b h) :
    ∃ v : germs p, IsUnit v ∧ Line.grad m ⨯₃ Line.grad h = v • (Line.grad m ⨯₃ Line.grad b) := by
  obtain ⟨u,v,⟨w,hu⟩,⟨z,hv⟩,hv',he⟩ := g.affine
  refine ⟨v,hv',?_⟩
  rw [he,grad_add,grad_mul,hu,hv]
  simp only [map_add,map_smul,cross_self,smul_zero,zero_add]

end Heat.Helmholtz.Singular
