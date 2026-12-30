module

public import Heat.Helmholtz.SingularFlat

@[expose] public section

/-! The normal direction on a singular exceptional sheet points along a fixed direction or through a fixed centre. -/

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

def position (p : Point) : Vec p := Line.pack (show AnalyticAt ℝ (fun x : Point => x) p from
  analyticAt_id)

def vector (p q : Point) : Vec p := fun i => Null.const p (q i)

lemma move_position (U : Vec p) : D U (position p) = U := by
  obtain ⟨V,hV,rfl⟩ := Umbilic.unpack U
  rw [position,Umbilic.transport_pack]
  funext i
  rw [Line.pack,Line.pack,Null.eq_iff]
  exact Eventually.of_forall fun x => congrFun (D_id (V x) x) i

def offset (X : Model p) (ρ : germs p) := normal X - ρ • position p

lemma Radial.follows_offset (hr : Radial X ρ L) (h : System M X) (i : Fin 3) :
    Follows L (offset X ρ i) := by
  intro U
  change D U (Singular.offset X ρ) i = _
  rw [Singular.offset,transport_sub,hr U,transport_smul,move_position,hr.curvature h]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Follows.normalize (hf : Follows L f) (hn : evaluate p f ≠ 0) :
    ∃ g : germs p, Follows L g ∧ evaluate p g = 1 :=
  ⟨_,hf.scale (evaluate p f)⁻¹,by rw [map_mul,Line.evaluate_const,inv_mul_cancel₀ hn]⟩

lemma Radial.normalize (hr : Radial X ρ L) (h : System M X) :
    ∃ g : germs p, Follows L g ∧ evaluate p g = 1 := by
  by_cases he : evaluate p ρ = 0
  · have hz : seed (normal X) ≠ 0 := by
      intro hz
      have hh := regular h
      simp [size,trans,hz] at hh
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    apply (hr.follows_offset h j).normalize
    simp only [offset,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,he,zero_mul,sub_zero]
    exact hj
  exact (show Follows L ρ from hr.curvature h).normalize he

lemma Radial.affine (hr : Radial X ρ L) (h : System M X) :
    ∃ (g : germs p) (r : ℝ) (q : Point), evaluate p g = 1 ∧
      normal X = g • (vector p q + Null.const p r • position p) := by
  obtain ⟨g,hg,he⟩ := hr.normalize h
  let r := evaluate p ρ
  let q := seed (offset X ρ)
  have heρ := (show Follows L ρ from hr.curvature h).same (hg.scale r)
    (by rw [map_mul,Line.evaluate_const,he,mul_one])
  refine ⟨g,r,q,he,?_⟩
  funext i
  have hz := (hr.follows_offset h i).same (hg.scale (q i))
    (by rw [map_mul,Line.evaluate_const,he,mul_one]; rfl)
  simp only [offset,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,heρ] at hz
  simp only [vector,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination hz

end Heat.Helmholtz.Singular
