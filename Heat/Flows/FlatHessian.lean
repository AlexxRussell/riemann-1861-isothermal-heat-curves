module

public import Heat.Flows.FlatObstruction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}


structure Hessian (p : Labels) where
  xx : Row p
  xy : Row p
  yy : Row p

namespace Hessian
variable (H : Hessian p)

def frame (u v : Row p) : System p :=
  ⟨![basis p 1,H.xx,H.xy,u],![basis p 2,H.xy,H.yy,v]⟩

lemma change (d : Labels) (r s t u w : Row p) :
    cov d ![r,s,t,u] w = cov d ![r,s,t,0] w + w 3 • u := by
  simp only [cov,Fin.sum_univ_four,Matrix.cons_val,smul_zero,add_zero,add_assoc]

lemma dx (u v w : Row p) : (H.frame u v).dx w = (H.frame 0 0).dx w + w 3 • u :=
  change _ _ _ _ _ _

lemma dy (u v w : Row p) : (H.frame u v).dy w = (H.frame 0 0).dy w + w 3 • v :=
  change _ _ _ _ _ _

def Closed (S : System p) := S.dy H.xx = S.dx H.xy ∧ S.dy H.xy = S.dx H.yy

lemma solve (a b c r : germs p) (hr : r * (a^2+b*c) = 1) (m n : Row p) :
    let u := r • (a • m + b • n)
    let v := r • (c • m - a • n)
    a • u + b • v = m ∧ c • u - a • v = n := by
  dsimp only
  constructor
  · calc
      _ = (r * (a^2+b*c)) • m := by module
      _ = m := by rw [hr,one_smul]
  · calc
      _ = (r * (a^2+b*c)) • n := by module
      _ = n := by rw [hr,one_smul]

lemma closed_of (u v : Row p)
    (ha : (-H.xy 3) • u + H.xx 3 • v = (H.frame 0 0).dx H.xy - (H.frame 0 0).dy H.xx)
    (hb : (-H.yy 3) • u - (-H.xy 3) • v = (H.frame 0 0).dx H.yy - (H.frame 0 0).dy H.xy) :
    H.Closed (H.frame u v) := by
  constructor
  · rw [dy,dx]
    rw [neg_smul] at ha
    linear_combination (norm := module) ha
  · rw [dy,dx]
    rw [neg_smul,neg_smul] at hb
    linear_combination (norm := module) hb

theorem complete_with (r : germs p) (hr : r * ((- H.xy 3)^2 + H.xx 3 * (- H.yy 3)) = 1) :
    let m := (H.frame 0 0).dx H.xy - (H.frame 0 0).dy H.xx
    let n := (H.frame 0 0).dx H.yy - (H.frame 0 0).dy H.xy
    let u := r • ((-H.xy 3) • m + H.xx 3 • n)
    let v := r • ((-H.yy 3) • m - (-H.xy 3) • n)
    H.Closed (H.frame u v) := by
  obtain ⟨ha,hb⟩ := solve (- H.xy 3) (H.xx 3) (- H.yy 3) _ hr
    ((H.frame 0 0).dx H.xy - (H.frame 0 0).dy H.xx)
    ((H.frame 0 0).dx H.yy - (H.frame 0 0).dy H.xy)
  exact H.closed_of _ _ ha hb

theorem complete (hu : IsUnit (H.xy 3 ^ 2-H.xx 3*H.yy 3)) :
    ∃ u v, H.Closed (H.frame u v) := by
  have hh : IsUnit ((- H.xy 3)^2 + H.xx 3 * (- H.yy 3)) := by
    convert hu using 1
    ring
  obtain ⟨q,hq⟩ := hh
  have hr := Units.inv_mul_of_eq hq
  exact ⟨_,_,H.complete_with _ hr⟩
end Hessian
end Flat
end Reduced
end Heat.Flows
