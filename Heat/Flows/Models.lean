module

public import Heat.Flows.Nine
public import Heat.Flows.Profile

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Explicit operators for the nine normalized shapes. The planar cases
use the coordinates S and h. The shift and possible squaring of S are
recovered from the first label on any connected regular domain. -/

namespace Quadratic

def radial (q : Labels) : Point := ![4*q 0,0,4*q 1]

lemma D.model (p q : ℝ) : Model (D.x p) (D.y q) (2*(1-p)) (2*(1-q))
    ![p*(p+1),p*q,q*(q+1)] radial := by
  refine ⟨D.x_data p,D.y_data q,fun z => ⟨4*z 2^2,?_⟩⟩
  rw [D.gr]
  apply three_coords <;>
    simp only [radial,pair,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Matrix.cons_val] <;> ring

lemma Q.model (a b : ℝ) : Model (Q.x a) (Q.y b) 2 2
    ![a,0,b] (fun q => ![4*q 0+4*a^2,4*a*b,4*q 1+4*b^2]) := by
  refine ⟨Q.x_data a,Q.y_data b,fun z => ⟨-8*z 2,?_⟩⟩
  rw [Q.gr]
  apply three_coords <;> simp only [pair,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Matrix.cons_val] <;> ring

lemma S.model (a : ℝ) : Model (S.x a) S.y 2 4
    ![-2,1,0] (fun q => ![4*q 0+4*a^2,0,4*q 1]) := by
  refine ⟨S.x_data a,S.y_data,fun z => ⟨4*a*z 1,?_⟩⟩
  rw [S.gr]
  apply three_coords <;> simp only [pair,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Matrix.cons_val] <;> ring

lemma J.model (a : ℝ) : Model J.r (J.h a) 4 0
    ![0,0,1] (fun q => ![4*q 0,2*q 1,0]) := by
  refine ⟨J.r_data,J.h_data a,fun z => ⟨z 0^2+z 1^2+a^2,?_⟩⟩
  rw [J.gr]
  apply three_coords <;> simp [pair]

lemma H.model (k : ℝ) : Model (H.x k) (H.y k) 0 0 ![1,0,1] (fun _ => ![1,0,0]) := by
  refine ⟨H.x_data k,H.y_data k,fun z => ⟨4*k^2*(z 0^2+z 1^2),?_⟩⟩
  rw [H.gr]
  apply three_coords <;> simp

lemma RealC.model {u v a b : ℝ} (hu : u^2+v^2=1) (ha : a^2+b^2=1) (d e : ℝ) :
    Model (RealC.x u v d) (RealC.x a b e) 4 4 ![0,1,0] radial := by
  refine ⟨RealC.x_data _ _ d hu,RealC.x_data _ _ e ha,
    fun z => ⟨4*RealC.mixed u v a b d e z,?_⟩⟩
  rw [RealC.gr hu ha]
  apply three_coords <;> simp [pair,radial]

lemma ComplexC.model {u v : ℝ} (hu : u^2-v^2=1) (d e : ℝ) :
    Model (ComplexC.x u v d e) (ComplexC.y u v d e) 4 0
      ![1,0,1] (fun q => ![4*q 0,2*q 1,0]) := by
  refine ⟨ComplexC.x_data _ _ d e hu,ComplexC.y_data _ _ d e,
    fun z => ⟨ComplexC.normY u v e z,?_⟩⟩
  rw [ComplexC.gr hu]
  apply three_coords <;> simp [pair]

lemma P.model_one (k : ℝ) : Model P.axis (P.aniso k) 0 (2*(1+k))
    ![0,0,1] (fun _ => ![1,0,0]) := by
  refine ⟨P.axis_data,P.aniso_data k,fun z => ⟨4*(z 1^2+k^2*z 2^2),?_⟩⟩
  rw [P.gram_aniso]
  apply three_coords <;> simp

lemma P.model_two (d : ℝ) : Model P.axis (P.parab d) 0 2
    ![0,0,1] (fun _ => ![1,0,0]) := by
  refine ⟨P.axis_data,P.parab_data d,fun z => ⟨4*(z 1^2+d^2),?_⟩⟩
  rw [P.gram_parab]
  apply three_coords <;> simp

lemma P.model_three {c s : ℝ} (hc : c^2+s^2=1) (d : ℝ) :
    Model P.axis (P.tilted c s d) 0 4 ![0,1,0] (fun q => ![1,0,4*q 1]) := by
  refine ⟨P.axis_data,P.tilted_data _ _ d hc,fun z => ⟨2*c*(c*z 0+s*z 1+d),?_⟩⟩
  rw [P.gram_tilted hc]
  apply three_coords <;> simp [pair]

end Quadratic
end Heat.Flows
