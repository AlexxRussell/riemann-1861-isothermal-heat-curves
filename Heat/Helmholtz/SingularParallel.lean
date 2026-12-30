module

public import Heat.Helmholtz.SingularAxis

@[expose] public section

/-! Algebra of radial functions and sums affine in a second coordinate. -/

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

def Along (m f : germs p) := ∃ u : germs p, Line.grad f = u • Line.grad m

def AffineOver (m b f : germs p) :=
  ∃ u v : germs p, Along m u ∧ Along m v ∧ f = u + v*b

lemma Along.const (m : germs p) (r : ℝ) : Along m (Null.const p r) :=
  ⟨0,by rw [Umbilic.grad_const,zero_smul]⟩

lemma Along.zero (m : germs p) : Along m 0 := Along.const m 0

lemma Along.one (m : germs p) : Along m 1 := Along.const m 1

lemma Along.self (m : germs p) : Along m m := ⟨1,(one_smul _ _).symm⟩

lemma Along.add (hf : Along m f) (hg : Along m g) : Along m (f+g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u+v,by rw [grad_add,hu,hv,add_smul]⟩

lemma Along.sub (hf : Along m f) (hg : Along m g) : Along m (f-g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u-v,by rw [grad_sub,hu,hv,sub_smul]⟩

lemma Along.mul (hf : Along m f) (hg : Along m g) : Along m (f*g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨g*u+f*v,by rw [grad_mul,hu,hv,add_smul,mul_smul,mul_smul]⟩

lemma Along.neg (hf : Along m f) : Along m (-f) := by
  simpa only [zero_sub] using (Along.zero m).sub hf

lemma Along.inverse (hf : Along m f) (h : g*f = 1) : Along m g := by
  obtain ⟨u,hu⟩ := hf
  have he := congrArg Line.grad h
  rw [grad_mul,hu,show Line.grad (1 : germs p) = 0 from Umbilic.grad_const p 1] at he
  have hh := congrArg (g • ·) (eq_neg_of_add_eq_zero_left he)
  rw [←mul_smul,h,one_smul,smul_neg,←mul_smul,←mul_smul,←neg_smul] at hh
  exact ⟨_,hh⟩

lemma Along.affine (hf : Along m f) (b : germs p) : AffineOver m b f :=
  ⟨f,0,hf,Along.zero m,by ring⟩

lemma AffineOver.self (m b : germs p) : AffineOver m b b :=
  ⟨0,1,Along.zero m,Along.one m,by ring⟩

lemma AffineOver.add (hf : AffineOver m b f) (hg : AffineOver m b g) :
    AffineOver m b (f+g) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  obtain ⟨w,z,hw,hz,rfl⟩ := hg
  exact ⟨u+w,v+z,hu.add hw,hv.add hz,by ring⟩

lemma AffineOver.sub (hf : AffineOver m b f) (hg : AffineOver m b g) :
    AffineOver m b (f-g) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  obtain ⟨w,z,hw,hz,rfl⟩ := hg
  exact ⟨u-w,v-z,hu.sub hw,hv.sub hz,by ring⟩

lemma AffineOver.scale (hf : AffineOver m b f) (hg : Along m g) : AffineOver m b (g*f) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  exact ⟨g*u,g*v,hg.mul hu,hg.mul hv,by ring⟩

lemma AffineOver.trans (hf : AffineOver m b f) (hb : AffineOver m h b) :
    AffineOver m h f := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  exact (hu.affine h).add (hb.scale hv)

end Heat.Helmholtz.Singular
