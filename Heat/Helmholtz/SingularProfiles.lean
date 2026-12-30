module

public import Heat.Helmholtz.SingularParallel
public import Heat.Helmholtz.SingularPrimitive
public import Heat.Weighted.Calculus

@[expose] public section

/-! Parallel gradients give genuine analytic one-variable profiles and allow radial integration. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ m l h z : germs p} {q : Point} {κ : ℝ}

variable {F G : Scalar} {φ ψ : ℝ → ℝ}

lemma noncritical (hF : AnalyticAt ℝ F p) (hu : IsUnit (Umbilic.speed (Null.atPoint hF))) :
    gradient F p ≠ 0 := by
  intro hz
  have he := (hu.map (evaluate p)).ne_zero
  rw [Umbilic.speed,Line.grad_at,Line.dot_pack,Line.evaluate_at] at he
  exact he (by change gradient F p ⬝ᵥ gradient F p = 0; rw [hz,zero_dotProduct])

lemma profile (hF : AnalyticAt ℝ F p) (hG : AnalyticAt ℝ G p)
    (hu : IsUnit (Umbilic.speed (Null.atPoint hF))) (h : Along (Null.atPoint hF) (Null.atPoint hG)) :
    Fiber.Envelope.LocalProfile F G p := by
  apply Fiber.Envelope.scalar_profile hF (noncritical hF hu) hG
  obtain ⟨u,hu⟩ := h
  have he : Line.grad (Null.atPoint hF) ⨯₃ Line.grad (Null.atPoint hG) = 0 := by
    rw [hu,map_smul,cross_self,smul_zero]
  rw [Line.grad_at,Line.grad_at,Line.cross_pack] at he
  have h₀ (j : Fin 3) := (Null.zero_iff (anaCoord (anaCross (anaGrad hF) (anaGrad hG)) j)).mp
    (congrFun he j)
  filter_upwards [eventually_all.mpr h₀] with x hx
  exact funext hx

lemma gradient_comp (hF : AnalyticAt ℝ F p) (hφ : AnalyticAt ℝ φ (F p))
    (hψ : AnalyticAt ℝ ψ (F p)) (he : ∀ᶠ x in 𝓝 (F p), HasDerivAt φ (ψ x) x) :
    Line.grad (Null.atPoint (hφ.comp hF)) =
      Null.atPoint (hψ.comp hF) • Line.grad (Null.atPoint hF) := by
  rw [Line.grad_at,Line.grad_at]
  funext j
  apply (Null.eq_iff (anaCoord (anaGrad (hφ.comp hF)) j)
    ((hψ.comp hF).mul (anaCoord (anaGrad hF) j))).mpr
  filter_upwards [hF.eventually_analyticAt,hF.continuousAt.eventually he] with x hx hx'
  exact congrFun ((Weighted.grad_scalar hx.differentiableAt hx'.differentiableAt).trans
    (by rw [hx'.deriv])) j

lemma Along.primitive (h : Along m f) (hu : IsUnit (Umbilic.speed m)) :
    ∃ g : germs p, Line.grad g = f • Line.grad m := by
  obtain ⟨F,hF,rfl⟩ := Null.rep m
  obtain ⟨G,hG,rfl⟩ := Null.rep f
  obtain ⟨ψ,hψ,he⟩ := profile hF hG hu h
  obtain ⟨φ,hφ,hφ'⟩ := Integral.primitive hψ
  rw [(Null.eq_iff hG (hψ.comp hF)).mpr he]
  exact ⟨_,gradient_comp hF hφ hψ hφ'⟩

lemma exponential (f : germs p) :
    ∃ g : germs p, IsUnit g ∧ Line.grad g = g • Line.grad f := by
  obtain ⟨F,hF,rfl⟩ := Null.rep f
  have he : AnalyticAt ℝ Real.exp (F p) := analyticAt_id.rexp'
  exact ⟨Null.atPoint (he.comp hF),Recovery.unit (Real.exp_ne_zero _),
    gradient_comp hF he he (Eventually.of_forall Real.hasDerivAt_exp)⟩

end Heat.Helmholtz.Singular
