module

public import Heat.Pencil.MatrixPlane

@[expose] public section

/-! Laplacian constraints on the symmetric products. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {K : Type} [Field K]

structure MatrixPencil (v : P K) (M N : Mat K) : Prop where
  left : Sym M
  right : Sym N
  base : Pencil v (Q M) (Q N)

variable {M N : Mat K} {v : P K}

lemma MatrixPencil.flip (w : MatrixPencil v M N) : MatrixPencil v N M :=
  ⟨w.right,w.left,w.base.flip⟩

lemma MatrixPencil.division (w : MatrixPencil v M N) {F G : P K} {a b c : K}
    (hf : F.IsHomogeneous 2)
    (he : L v = Q M*(C a*Q M + C b*Q N) + Q N*(C c*Q N) + (Q M*F + Q N*G)) :
    Plane (Q M) (Q N) F ∧ Plane (Q M) (Q N) G := by
  apply Grid.split w.base hf
  have h : Grid (Q M) (Q N) (Q M*(C a*Q M+C b*Q N)+Q N*(C c*Q N)) :=
    ⟨_,_,⟨a,b,rfl⟩,(Plane.second _ _).scale c,rfl⟩
  have e := w.base.quartic.sub h
  rwa [he,add_sub_cancel_left] at e

lemma MatrixPencil.tangent_products (w : MatrixPencil v M N) {a b : K}
    (he : v = C a*Q M^3 + C b*(Q M^2*Q N)) :
    Plane (Q M) (Q N) (C (24*a)*Q (M*M) + C (8*b)*Q (jordan M N)) ∧
    Plane (Q M) (Q N) (C (8*b)*Q (M*M)) := by
  apply w.division (a := 6*a*tr M + 2*b*tr N) (b := 4*b*tr M) (c := 0)
    (((homogeneous_Q _).C_mul _).add ((homogeneous_Q _).C_mul _))
  rw [he,L_add,L_scale,L_scale,L_cube,L_mul,L_sq,G_sq,LQ _ w.left,LQ _ w.right,
    GQ M M w.left w.left,G_jordan M N w.left w.right]
  simp only [map_zero,map_mul,map_ofNat,map_add]
  ring

lemma MatrixPencil.cube_products (w : MatrixPencil v M N) {a b : K}
    (he : v = C a*Q M^3 + C b*Q N^3) :
    Plane (Q M) (Q N) (C (24*a)*Q (M*M)) ∧ Plane (Q M) (Q N) (C (24*b)*Q (N*N)) := by
  apply w.division (a := 6*a*tr M) (b := 0) (c := 6*b*tr N) ((homogeneous_Q _).C_mul _)
  rw [he,L_add,L_scale,L_scale,L_cube,L_cube,LQ _ w.left,LQ _ w.right,
    GQ M M w.left w.left,GQ N N w.right w.right]
  simp only [map_zero,map_mul,map_ofNat]
  ring

lemma MatrixPencil.trace_term (w : MatrixPencil v M N) (hm : Within M N (M*M)) :
    Plane (Q M) (Q N) (L (Q M^2)) := by
  have e : L (Q M^2) = C (4*tr M)*Q M + C 8*Q (M*M) := by
    rw [L_sq,LQ _ w.left,GQ M M w.left w.left]
    simp only [map_mul,map_ofNat]
    ring
  rw [e]
  exact ((Plane.first _ _).scale _).add (hm.plane.scale _)

lemma MatrixPencil.cube_lap (w : MatrixPencil v M N) {a b c d l m : K}
    (e : v = C l*Q M^3 + C m*Q N^3)
    (hm : M*M = a • M + b • N) (hn : N*N = c • M + d • N) :
    L v = C (6*l*(tr M+4*a))*Q M^2 + C (6*m*(tr N+4*d))*Q N^2 +
      C (24*(l*b+m*c))*(Q M*Q N) := by
  rw [e,L_add,L_scale,L_scale,L_cube,L_cube,LQ _ w.left,LQ _ w.right,
    GQ M M w.left w.left,GQ N N w.right w.right,hm,hn,Q_add,Q_add,Q_scale,Q_scale,Q_scale,Q_scale]
  simp only [map_add,map_mul,map_ofNat]
  ring

lemma L2_matrix_cube {M : Mat K} (hm : Sym M) :
    L (L (Q M^3)) =
      C (24*(tr M)^2 + 48*tr (M*M))*Q M +
      C (96*tr M)*Q (M*M) + C 192*Q (M*M*M) := by
  have h : L (Q M^3) = C (6*tr M)*Q M^2 + C 24*(Q M*Q (M*M)) := by
    rw [L_cube,LQ _ hm,GQ M M hm hm]
    simp only [map_mul,map_ofNat]
    ring
  rw [h,L_add,L_scale,L_scale,L_sq,L_mul,LQ _ hm,LQ _ hm.sq,
    GQ M M hm hm,GQ M (M*M) hm hm.sq,← Matrix.mul_assoc]
  simp only [map_mul,map_add,map_pow,map_ofNat]
  ring

variable [CharZero K]

lemma MatrixPencil.tangent (w : MatrixPencil v M N) {a b : K} (hb : b ≠ 0)
    (e : v = C a*Q M^3 + C b*(Q M^2*Q N)) :
    Within M N (M*M) ∧ Within M N (jordan M N) := by
  obtain ⟨h₁,h₂⟩ := w.tangent_products e
  have hb' : 8*b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hm := Plane.unscale hb' h₂
  have h := h₁.sub (hm.scale (24*a))
  rw [add_sub_cancel_left] at h
  exact ⟨Within.of_plane w.left w.right w.left.sq hm,
    Within.of_plane w.left w.right (w.left.jprod w.right) (Plane.unscale hb' h)⟩

lemma MatrixPencil.pure (w : MatrixPencil v M N) {a : K} (ha : a ≠ 0)
    (e : v = C a*Q M^3) : Within M N (M*M) ∧ Within M N (M*M*M) := by
  have h := w.tangent_products (a := a) (b := 0) (by simpa using e)
  have hm := h.1
  rw [mul_zero,map_zero,zero_mul,add_zero] at hm
  have hm' := Plane.unscale (mul_ne_zero (by norm_num : (24:K) ≠ 0) ha) hm
  have hq := w.base.quadratic
  rw [e,L_scale,L_scale,L2_matrix_cube w.left] at hq
  have h' := (Plane.unscale ha hq).sub (((Plane.first _ _).scale
    (24*(tr M)^2+48*tr (M*M))).add (hm'.scale (96*tr M)))
  rw [add_sub_cancel_left] at h'
  exact ⟨Within.of_plane w.left w.right w.left.sq hm',
    Within.of_plane w.left w.right w.left.cube (Plane.unscale (by norm_num : (192:K) ≠ 0) h')⟩

lemma MatrixPencil.cubes (w : MatrixPencil v M N) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : v = C a*Q M^3 + C b*Q N^3) :
    Within M N (M*M) ∧ Within M N (N*N) := by
  obtain ⟨h₁,h₂⟩ := w.cube_products e
  have h : (24:K) ≠ 0 := by norm_num
  exact ⟨Within.of_plane w.left w.right w.left.sq (Plane.unscale (mul_ne_zero h ha) h₁),
    Within.of_plane w.left w.right w.right.sq (Plane.unscale (mul_ne_zero h hb) h₂)⟩

lemma MatrixPencil.cross (w : MatrixPencil v M N) {a b c d l m : K}
    (e : v = C l*Q M^3 + C m*Q N^3)
    (hm : M*M = a • M + b • N) (hn : N*N = c • M + d • N) :
    l*b+m*c = 0 ∨ Within M N (jordan M N) := by
  by_cases h : l*b+m*c = 0
  · exact Or.inl h
  right
  have hq := w.base.quadratic
  rw [w.cube_lap e hm hn,L_add,L_add,L_scale,L_scale,L_scale] at hq
  have h₁ := w.trace_term ⟨a,b,hm⟩
  have h₂ := (w.flip.trace_term ⟨d,c,hn.trans (add_comm ..)⟩).flip
  have h₃ := hq.sub ((h₁.scale (6*l*(tr M+4*a))).add (h₂.scale (6*m*(tr N+4*d))))
  rw [add_sub_cancel_left] at h₃
  have h₄ := Plane.unscale (mul_ne_zero (by norm_num : (24:K) ≠ 0) h) h₃
  have he : L (Q M*Q N) = C (2*tr N)*Q M + C (2*tr M)*Q N + C 4*Q (jordan M N) := by
    rw [L_mul,LQ _ w.left,LQ _ w.right,G_jordan M N w.left w.right,map_ofNat]
    ring
  rw [he] at h₄
  have h₅ := h₄.sub (show Plane (Q M) (Q N) (C (2*tr N)*Q M + C (2*tr M)*Q N) from ⟨_,_,rfl⟩)
  rw [add_sub_cancel_left] at h₅
  exact Within.of_plane w.left w.right (w.left.jprod w.right)
    (Plane.unscale (by norm_num : (4:K) ≠ 0) h₅)

end Heat.Normal
