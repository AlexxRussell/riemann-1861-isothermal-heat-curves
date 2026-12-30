module

public import Heat.Helmholtz.SingularEquation
public import Heat.Helmholtz.SingularConverse

@[expose] public section

/-! The angular family is exactly a collection of six analytic one-variable profiles satisfying the radial equations. -/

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

open Null (const)
variable {μ : ℝ} {A₀ : Scalar} {φ ψ : ℝ → ℝ}

def Profile (hA : AnalyticAt ℝ A₀ p) (h f : germs p) (κ r s μ : ℝ) :=
  ∃ φ ψ : ℝ → ℝ, ∃ hφ : AnalyticAt ℝ φ (A₀ p), ∃ hψ : AnalyticAt ℝ ψ (A₀ p),
    f = Null.atPoint (hφ.comp hA) + Null.atPoint (hψ.comp hA)*h ∧
    RadialSystem (Null.atPoint hA) κ r s μ φ ψ

lemma Along.compose (hA : AnalyticAt ℝ A₀ p) (hu : IsUnit (Umbilic.speed (Null.atPoint hA)))
    (hf : Along (Null.atPoint hA) f) :
    ∃ φ : ℝ → ℝ, ∃ hφ : AnalyticAt ℝ φ (A₀ p), f = Null.atPoint (hφ.comp hA) := by
  obtain ⟨F,hF,rfl⟩ := Null.rep f
  obtain ⟨φ,hφ,he⟩ := profile hA hF hu hf
  exact ⟨φ,hφ,(Null.eq_iff _ _).mpr he⟩

lemma profile_iff (hA : AnalyticAt ℝ A₀ p) (k : Angular (Null.atPoint hA) h κ r s) :
    Mode (Null.atPoint hA) h f r s μ ↔ Profile hA h f κ r s μ := by
  constructor
  · rintro ⟨u,v,hu,hv,he,he'⟩
    obtain ⟨φ,hφ,rfl⟩ := Along.compose hA k.regular hu
    obtain ⟨ψ,hψ,rfl⟩ := Along.compose hA k.regular hv
    exact ⟨φ,ψ,hφ,hψ,he,(system_iff hA k.axis k.regular hφ hψ).mp he'⟩
  rintro ⟨φ,ψ,hφ,hψ,he,he'⟩
  exact ⟨_,_,⟨_,grad_scalar hA hφ⟩,⟨_,grad_scalar hA hψ⟩,he,
    (system_iff hA k.axis k.regular hφ hψ).mpr he'⟩

def Profiles (G : Fin 3 → germs p) (μ ν σ : ℝ) :=
  ∃ (A₀ : Scalar) (hA : AnalyticAt ℝ A₀ p) (h : germs p) (κ r s : ℝ), Angular (Null.atPoint hA) h κ r s ∧
    ∀ i, Profile hA h (G i) κ r s (![μ,ν,σ] i)

theorem profiles_iff {G : Fin 3 → germs p} {ν σ : ℝ} :
    Family G μ ν σ ↔ Profiles G μ ν σ := by
  constructor
  · rintro ⟨m,h,κ,r,s,ha,hf⟩
    obtain ⟨A,hA,rfl⟩ := Null.rep m
    exact ⟨A,hA,h,κ,r,s,ha,fun i => (profile_iff hA ha).mp (hf i)⟩
  rintro ⟨A,hA,h,κ,r,s,ha,hf⟩
  exact ⟨_,_,_,_,_,ha,fun i => (profile_iff hA ha).mpr (hf i)⟩

end Heat.Helmholtz.Singular
