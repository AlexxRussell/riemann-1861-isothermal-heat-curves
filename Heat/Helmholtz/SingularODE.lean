module

public import Heat.Helmholtz.SingularVariation

@[expose] public section

/-! The pair of radial equations is necessary and sufficient for each mode once the common angular coordinate is fixed. -/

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

variable {μ : ℝ}

def Equations (m u v : germs p) (r s μ : ℝ) :=
  Umbilic.speed m * Line.lap u + Null.const p r * v =
    Null.const p μ * Umbilic.speed m * u ∧
  Umbilic.speed m * Line.lap v + Null.const p s * v =
    Null.const p μ * Umbilic.speed m * v

def Mode (m h f : germs p) (r s μ : ℝ) :=
  ∃ u v : germs p, Along m u ∧ Along m v ∧ f = u + v*h ∧ Equations m u v r s μ

lemma Angular.product (a : Angular m h κ r s) (hv : Along m v) (u : germs p) :
    Umbilic.speed m * Line.lap (u+v*h) =
      (Umbilic.speed m * Line.lap u + Null.const p r * v) +
      (Umbilic.speed m * Line.lap v + Null.const p s * v)*h := by
  have hz : Line.grad v ⬝ᵥ Line.grad h = 0 := by
    obtain ⟨t,ht⟩ := hv
    rw [ht,smul_dotProduct,smul_eq_mul,show Line.grad m ⬝ᵥ Line.grad h = 0 from a.invariant,
      mul_zero]
  rw [Line.lap_add,Recovery.lap_mul,hz]
  linear_combination v * a.equation

lemma Angular.mode (a : Angular m h κ r s) (hf : AffineOver m h f) (he : Line.Eigen μ f) :
    Mode m h f r s μ := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  refine ⟨u,v,hu,hv,rfl,?_⟩
  have hw (w : germs p) (hh : Along m w) (j : ℝ) : Along m (Umbilic.speed m * Line.lap w +
      Null.const p j*v - Null.const p μ*Umbilic.speed m*w) :=
    ((a.axis.speed_along.mul (hh.lap a.axis a.regular)).add ((Along.const m _).mul hv)).sub
      (((Along.const m _).mul a.axis.speed_along).mul hh)
  have ha := a.product hv u
  rw [show Line.lap (u + v*h) = _ from he] at ha
  obtain ⟨ha,hb⟩ := a.independent.split (hw u hu r) (hw v hv s) (by linear_combination -ha)
  exact ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩

lemma Angular.eigen (a : Angular m h κ r s) (hf : Mode m h f r s μ) : Line.Eigen μ f := by
  obtain ⟨u,v,_,hv,rfl,h₀,h₁⟩ := hf
  unfold Line.Eigen
  apply a.regular.mul_left_cancel
  rw [a.product hv,h₀,h₁]
  ring

lemma Panel.mode (k : Panel M X m κ) (hg : Gauge m X.b h) (ha : Angular m h κ r s)
    (hf : walk X.field f = 0) (he : Line.Eigen μ f) : Mode m h f r s μ := by
  apply ha.mode _ he
  apply AffineOver.trans _ hg.inverse
  apply k.affine hf
  rw [show Line.lap f = _ from he,walk_mul,walk_const,hf,zero_mul,mul_zero,zero_add]

end Heat.Helmholtz.Singular
