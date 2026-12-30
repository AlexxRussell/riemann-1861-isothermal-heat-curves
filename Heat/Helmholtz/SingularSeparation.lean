module

public import Heat.Helmholtz.SingularGauge

@[expose] public section

/-! On a regular transverse chart the affine coefficients are unique. Invariance along the normal then makes both coefficients constant. -/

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

def Separate (m h : germs p) :=
  IsUnit ((Line.grad m ⨯₃ Line.grad h) ⬝ᵥ (Line.grad m ⨯₃ Line.grad h))

lemma Panel.separate (k : Panel M X m κ) (g : Gauge m X.b h) : Separate m h := by
  obtain ⟨v,hv,he⟩ := g.independent
  rw [Separate,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact hv.mul (hv.mul k.across)

lemma Separate.split (hs : Separate m h) (hu : Along m u) (hv : Along m v)
    (he : u+v*h = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨w,hu⟩ := hu
  obtain ⟨z,hv⟩ := hv
  let T := Line.grad m ⨯₃ Line.grad h
  have ht : v • T = 0 := by
    have hh := congrArg (fun f => Line.grad m ⨯₃ Line.grad f) he
    simp only [grad_add,grad_mul,hu,hv,map_add,map_smul,cross_self,smul_zero,zero_add,
      show Line.grad (0:germs p) = 0 from Umbilic.grad_const p 0,map_zero] at hh
    exact hh
  have hz : v = 0 := by
    apply (mul_eq_zero.mp (show v*(T ⬝ᵥ T) = 0 from ?_)).resolve_right hs.ne_zero
    rw [←smul_eq_mul,←smul_dotProduct,ht,zero_dotProduct]
  exact ⟨by simpa only [hz,zero_mul,add_zero] using he,hz⟩

lemma Separate.constant (hs : Separate m h) (ha : Axis m κ) (hk : IsUnit (Umbilic.speed m))
    (hh : walk (Line.grad m) h = 0) (hf : AffineOver m h f)
    (he : walk (Line.grad m) f = 0) : ∃ r s : ℝ, f = Null.const p r + Null.const p s*h := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  rw [walk_add,walk_mul,hh,mul_zero,add_zero] at he
  obtain ⟨hu',hv'⟩ := hs.split (hu.radial ha hk) (hv.radial ha hk) he
  exact ⟨_,_,congrArg₂ (fun u v => u + v*h) (hu.constant hk hu') (hv.constant hk hv')⟩

end Heat.Helmholtz.Singular
