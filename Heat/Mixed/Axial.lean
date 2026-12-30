module

public import Heat.Mixed.Blocks
public import Heat.Mixed.Distinct

@[expose] public section

/-! Classification of the repeated-eigenvalue cases of the mixed rule. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma radial4_generated (X Y Z : ℝ) : Generated ρ (z^2) 2 (radial4 X Y Z) := by
  have h := Generated.first ρ (z^2)
  have k := Generated.second ρ (z^2)
  rw [radial4,show z^4 = (z^2)^2 by ring]
  exact (((h.pow 2).scale X).add ((h.mul k).scale Y)).add ((k.pow 2).scale Z)

lemma axial_factor (a c X Y Z u : ℝ) :
    SixFamilies (factor (D a a c) (radial4 X Y Z) u) := by
  rw [← axial_D,factor,sub_eq_add_neg,← neg_mul,← map_neg]
  have h := axial_generated a c
  exact (axial_first (h.mul ((radial4_generated X Y Z).add ((h.pow 2).scale (-u))))).direct

lemma slab_four (c Z u : ℝ) {H : Poly} (h : Planar 4 H) :
    SixFamilies (factor (D 0 0 c) (radial4 0 0 Z + H) u) := by
  have e : factor (D 0 0 c) (radial4 0 0 Z + H) u =
      C c*(z^2*(C (Z-u*c^2)*z^4 + H)) := by
    simp only [factor,D,radial4,map_zero,map_sub,map_mul,map_pow]
    ring
  rw [e]
  exact (Fifth.direct (Or.inr (Or.inl ⟨_,_,h,rfl⟩))).scale _

lemma slab_three (c Z u : ℝ) {K : Poly} (h : Planar 3 K) :
    SixFamilies (factor (D 0 0 c) (radial4 0 0 Z + z*K) u) := by
  have e : factor (D 0 0 c) (radial4 0 0 Z + z*K) u =
      C c*(z^3*(C (Z-u*c^2)*z^3 + K)) := by
    simp only [factor,D,radial4,map_zero,map_sub,map_mul,map_pow]
    ring
  rw [e]
  exact (Fifth.direct (Or.inr (Or.inr (Or.inl ⟨_,_,h,rfl⟩)))).scale _

lemma plane_four (a X u : ℝ) {H : Poly} (h : Planar 4 H) :
    SixFamilies (factor (D a a 0) (radial4 X 0 0 + H) u) := by
  have hh : (radial4 X 0 0 + H).IsHomogeneous 4 :=
    ((radial4_generated X 0 0).homogeneous degree_ρ (degree_z.pow 2)).add h.1.1
  apply fixed_factor (degree_D ..) hh (D_fixed ..)
  simp [Fixed,directional,axis,Pi.single_apply,radial4,ρ,x,y,h.2]

lemma plane_three (a X u : ℝ) {K : Poly} (h : Planar 3 K) :
    SixFamilies (factor (D a a 0) (radial4 X 0 0 + z*K) u) := by
  have e : factor (D a a 0) (radial4 X 0 0 + z*K) u =
      C a*(ρ*(C (X-u*a^2)*ρ^2 + z*K)) := by
    rw [← axial_D]
    simp only [factor,axialQ,radial4,map_zero,map_sub,map_mul,map_pow]
    ring
  rw [e]
  exact (Fifth.direct (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,h,rfl⟩))))).scale _

lemma repeated_four {a X u : ℝ} (he : 2*X = -3*u*a^2) {H : Poly} (h : Planar 4 H) :
    SixFamilies (factor (D a a (2*a)) (radial4 X 0 0 + H) u) := by
  let r := -u*a^2/2
  have e : D a a (2*a) = C a*q5 := by rw [← axial_D,axialQ,q5,map_mul,map_ofNat]; ring
  have e₁ : (C X : Poly) = 3*C r := by
    rw [← map_ofNat (C : ℝ →+* Poly) 3,← map_mul]
    congr 1
    unfold r; linarith
  have e₂ : (C u * C a^2 : Poly) = -2*C r := by
    rw [← map_pow,← map_mul,← map_ofNat (C : ℝ →+* Poly) 2,← map_neg,← map_mul]
    congr 1
    unfold r; ring
  have hf : factor (D a a (2*a)) (radial4 X 0 0 + H) u = C a*fifth r H := by
    rw [factor,e,radial4,fifth,e₁,mul_pow,← mul_assoc (C u),e₂,map_zero]
    ring
  rw [hf]
  exact (Fifth.direct (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,h,rfl⟩))))).scale _

lemma Weights.double {a c s u d : ℝ} {f : Poly} (w : Weights a a c s u d f) (hc : a ≠ c) :
    SixFamilies (factor (D a a c) f u) := by
  obtain ⟨X,Y,Z,H,K,hax,hh,hk,hw,hk',rfl⟩ := w.blocks hc
  by_cases hs : s = 4*a
  · subst s
    rw [hk' (by intro e; apply hc; linarith),mul_zero,add_zero]
    by_cases ha : a = 0
    · subst a
      obtain ⟨rfl,rfl⟩ := hax.zero_plane hc.symm
      exact slab_four _ _ _ hh
    by_cases hc' : c = 0
    · subst c
      obtain ⟨rfl,rfl⟩ := hax.zero_axis ha
      exact plane_four _ _ _ hh
    obtain ⟨ec,ex,rfl,rfl⟩ := hax.four ha hc' hc
    rw [ec]
    exact repeated_four ex hh
  rw [hw hs,add_zero]
  by_cases hs' : s = 3*a+c
  · subst s
    by_cases ha : a = 0
    · subst a
      obtain ⟨rfl,rfl⟩ := hax.zero_plane hc.symm
      exact slab_three _ _ _ hk
    by_cases hc' : c = 0
    · subst c
      obtain ⟨rfl,rfl⟩ := hax.zero_axis ha
      exact plane_three _ _ _ hk
    exact (hax.not_three ha hc' hc).elim
  rw [hk' hs',mul_zero,add_zero]
  exact axial_factor _ _ _ _ _ _

lemma radial_R5 {v p : Poly} (hp : p.IsHomogeneous 4) (a : ℝ) (hq : L p = C a * R)
    (h : R5 v p (C a * R)) : SixFamilies v := by
  obtain ⟨α,β,he⟩ := h
  have ht : L (R^2) = C (20:ℝ)*R := by
    norm_num [R,ρ,x,y,z,L,pderiv_pow,pderiv_mul,pderiv_numeral,map_ofNat]
    ring
  have hk : Solid 4 (C (a*α)*(p-C (a/20)*R^2)) := by
    refine ⟨(hp.sub ((degree_R.pow 2).C_mul _)).C_mul _,?_⟩
    rw [L_scale,L_sub,hq,L_scale,ht,← mul_assoc,← map_mul,div_mul_cancel₀ _ (by norm_num),
      sub_self,mul_zero]
  apply Fifth.direct
  refine Or.inl ⟨a*(α*(a/20)+β*a^2),_,hk,?_⟩
  rw [he]
  simp only [map_mul,map_add,map_pow]
  ring

theorem axial_R5 {v : Poly} (hv : v.IsHomogeneous 6) (a c : ℝ)
    (hq : L (L v) = axialQ a c) (h : R5 v (L v) (axialQ a c)) : SixFamilies v := by
  by_cases he : a = c
  · subst c
    rw [axial_D,← radial_D] at hq h
    exact radial_R5 (lap_homogeneous hv) a hq h
  obtain ⟨α,β,e⟩ := h
  by_cases hα : α = 0
  · rw [hα,map_zero,zero_mul,zero_add] at e
    rw [e]
    exact (axial_first (((axial_generated a c).pow 3).scale _)).direct
  rw [axial_D] at e hq
  obtain ⟨s,u,d,f,w,hf⟩ := mixed_shift hv hq hα e
  rw [hf]
  exact (w.double he).scale _

end Heat.Normal
