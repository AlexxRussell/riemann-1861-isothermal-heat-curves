module

public import Heat.Helmholtz.RootsShear
public import Heat.Helmholtz.SingularStamp

@[expose] public section

/-! The mixed test only uses the common second jet and the normalized labels. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

open Singular (Lead pairA pairB Step Stable)
open Umbilic (Vec)
open Recovery (strand level)

variable {V : Vec p} {n : ℕ} {i : Fin 3} {f g u v : germs p} {r s : ℝ}

open Singular (same_gradient same_hessian)
open Recovery (stamp_spatial stamp_label)

lemma values (he : Y.stamp = X.stamp) :
    evaluate p (leanA Y) = evaluate p (leanA X) ∧
    evaluate p (leanB Y) = evaluate p (leanB X) ∧
    evaluate p (Y.U 0 0) = evaluate p (X.U 0 0) ∧
    evaluate p (Y.V 0 0) = evaluate p (X.V 0 0) := by
  have hs := stamp_spatial he
  have hu := (stamp_label he).slope 0 0 (by decide)
  have hv := (stamp_label he).cross 0 0 (by decide)
  rw [Pi.sub_apply,Pi.sub_apply,Line.zero_jet,map_sub,sub_eq_zero] at hu hv
  simp only [leanA,leanB,Singular.eval_H,Model.field,Singular.seed_cross,hu,hv,
    same_gradient hs.first,same_gradient hs.last,same_hessian hs.first,same_hessian hs.last,
    and_self]

lemma tilt_same (he : Y.stamp = X.stamp) :
    evaluate p (tilt Y) = evaluate p (tilt X) := by
  obtain ⟨ha,hb,hu,hv⟩ := values he
  simp only [tilt,map_pow,map_mul,map_sub,map_add,ha,hb,hu,hv]

lemma lead_mul (hf : Lead V n i f g r) (hu : Lead V n i u v s)
    (he : evaluate p g = evaluate p f) :
    Lead V n i (f*u) (g*v) (r*evaluate p u+evaluate p f*s) := by
  intro t
  rw [show t*(g*v-f*u) = (t*u)*(g-f)+(t*g)*(v-u) by ring,
    Umbilic.grad_add,Pi.add_apply,map_add,hf (t*u),hu (t*g),map_mul,map_mul,he]
  ring

lemma lead_sq (hf : Lead V n i f g r) (he : evaluate p g = evaluate p f) :
    Lead V n i (f^2) (g^2) (2*evaluate p f*r) := by
  rw [sq,sq,show 2*evaluate p f*r=r*evaluate p f+evaluate p f*r by ring]
  exact lead_mul hf hf he

end Heat.Helmholtz.Roots
