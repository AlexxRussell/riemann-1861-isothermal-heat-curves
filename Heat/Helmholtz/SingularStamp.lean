module

public import Heat.Helmholtz.SingularStrata

@[expose] public section

/-! A common second jet transports the first anisotropy test, so the ordinary comparison uses only one finite record. -/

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

open Recovery (stamp_spatial stamp_label)
open Line (vanish zero_jet)

lemma same_gradient (he : g-f ∈ Recovery.jet (vanish p 0) 2) :
    seed (Line.grad g) = seed (Line.grad f) := by
  funext i
  have hi := lower_grad (down he) i
  rw [Recovery.at_zero,zero_jet,grad_sub,Pi.sub_apply,map_sub,sub_eq_zero] at hi
  exact hi

lemma same_hessian (he : g-f ∈ Recovery.jet (vanish p 0) 2) :
    derivative (Line.grad g) = derivative (Line.grad f) := by
  funext i j
  have hi := lower_grad (lower_grad he j) i
  rw [Recovery.at_zero,zero_jet,grad_sub,Pi.sub_apply,grad_sub,Pi.sub_apply,
    map_sub,sub_eq_zero] at hi
  exact hi

lemma isotropic_iff (he : Y.stamp = X.stamp) : isotropic Y ↔ isotropic X := by
  have hp : pivot Y = pivot X := by
    have hc := (stamp_label he).cross 0 0 (by decide)
    rw [Pi.sub_apply,Pi.sub_apply,zero_jet,map_sub,sub_eq_zero] at hc
    exact hc
  have hs := stamp_spatial he
  simp only [isotropic,seed_normal,first,hp,same_gradient hs.first,same_gradient hs.last,
    same_hessian hs.first,same_hessian hs.last]

lemma Ordinary.primary_pair (hx : Ordinary X) (hy : Ordinary Y) (he : Y.stamp = X.stamp) :
    Primary X Y := by
  by_cases ho : isotropic X
  · exact Or.inr ⟨hx.primary ho,hy.primary ((isotropic_iff he).mpr ho)⟩
  exact Or.inl ho

end Heat.Helmholtz.Singular
