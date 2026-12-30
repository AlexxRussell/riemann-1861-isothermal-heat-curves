module

public import Heat.Helmholtz.SingularGram

@[expose] public section

/-! A regular pair in the angular family has a nonstationary Gram line with singular direction. -/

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

structure LineSeed (f g : germs p) : Prop where
  active : seed (alongGram f g) ≠ 0
  wedge : alongGram f g ⨯₃ secondGram f g = 0
  singularity : alongGram f g 0 * alongGram f g 2 = (alongGram f g 1)^2

lemma determinant_unit (hf : Components m h f u v) (hg : Components m h g w z)
    (hs : Separate f g) : IsUnit (u*z-v*w) := by
  change IsUnit (direction f g ⬝ᵥ direction f g) at hs
  rw [hf.pair hg,smul_dotProduct,smul_eq_mul] at hs
  exact isUnit_of_mul_isUnit_left hs

lemma column_nonzero (hd : IsUnit (u*z-v*w)) : seed (column v z) ≠ 0 := by
  intro h
  have hv : evaluate p v * evaluate p v = 0 :=
    (map_mul (evaluate p) v v).symm.trans (congrFun h 0)
  have hz : evaluate p z * evaluate p z = 0 :=
    (map_mul (evaluate p) z z).symm.trans (congrFun h 2)
  have he := (hd.map (evaluate p)).ne_zero
  rw [map_sub,map_mul,map_mul,mul_self_eq_zero.mp hv,mul_self_eq_zero.mp hz] at he
  simp at he

lemma Angular.line (a : Angular m h κ r s) (hf : AffineOver m h f) (hg : AffineOver m h g)
    (hs : Separate f g) : LineSeed f g := by
  obtain ⟨u,v,hf⟩ := components hf a.regular
  obtain ⟨w,z,hg⟩ := components hg a.regular
  have hd := determinant_unit hf hg hs
  constructor
  · rw [a.gram_first hf hg,seed_smul,hf.pair hg,walk_scalar]
    exact smul_ne_zero ((hd.mul a.rate).map (evaluate p)).ne_zero (column_nonzero hd)
  · simp only [a.gram_first hf hg,a.gram_second hf hg,map_smul,LinearMap.smul_apply,
      cross_self,smul_zero]
  rw [a.gram_first hf hg]
  simp only [column,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
  ring

lemma Angular.rank (a : Angular m h κ r s) (hf : AffineOver m h f)
    (hg : AffineOver m h g) (hc : AffineOver m h c) :
    Line.grad c ⬝ᵥ direction f g = 0 := by
  obtain ⟨u,v,hf⟩ := components hf a.regular
  obtain ⟨w,z,hg⟩ := components hg a.regular
  obtain ⟨_,_,hc⟩ := components hc a.regular
  rw [hf.pair hg,dotProduct_smul,dotProduct_comm,show direction m h ⬝ᵥ Line.grad c = 0
    from hc.basic,smul_zero]

lemma Mode.affine {μ : ℝ} (hf : Mode m h f r s μ) : AffineOver m h f := by
  obtain ⟨u,v,hu,hv,he,_⟩ := hf
  exact ⟨_,_,hu,hv,he⟩

end Heat.Helmholtz.Singular
