module

public import Heat.Helmholtz.SingularSeparation

@[expose] public section

/-! The invariant transverse coordinate satisfies the angular eigenfunction equation up to an additive constant. -/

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

lemma Along.cross_term (hv : Along m v) (k : Panel M X m κ) :
    AffineOver m X.b (Line.grad v ⬝ᵥ Line.grad X.b) := by
  obtain ⟨u,hu⟩ := hv
  rw [hu,smul_dotProduct,smul_eq_mul]
  exact k.affine_radial.scale (parallel_factor k.unit hu)

lemma Panel.affine_lap_b (k : Panel M X m κ) : AffineOver m X.b (Line.lap X.b) := by
  rw [k.system.lapB]
  exact (k.affine_a.scale (Along.const m _)).add ((AffineOver.self m _).scale (Along.const m _))

lemma Panel.affine_lap (k : Panel M X m κ) (hf : AffineOver m X.b f) :
    AffineOver m X.b (Line.lap f) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  rw [Line.lap_add,Recovery.lap_mul]
  have h₂ : Along m 2 := by
    simpa only [map_ofNat] using Along.const m 2
  exact ((hu.lap k.kind k.unit).affine _).add (((k.affine_lap_b.scale hv).add
    ((AffineOver.self m _).scale (hv.lap k.kind k.unit))).add ((hv.cross_term k).scale h₂))

lemma Panel.equation (k : Panel M X m κ) (g : Gauge m X.b h) :
    ∃ r s : ℝ, Umbilic.speed m * Line.lap h = Null.const p r + Null.const p s*h := by
  obtain ⟨u,v,hu,hv,_,he⟩ := g.affine
  have ht : AffineOver m X.b h := ⟨u,v,hu,hv,he⟩
  exact (k.separate g).constant k.kind k.unit g.flat
    (((k.affine_lap ht).scale k.kind.speed_along).trans g.inverse) (k.kind.invariant g.flat)

end Heat.Helmholtz.Singular
