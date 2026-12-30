module

public import Heat.Pencil.Span

@[expose] public section

/-! Polarization identities for the symmetric matrix pencil. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {K : Type} [Field K] {M N T U : Mat K}

def Within (M N T : Mat K) : Prop := ∃ a b : K, T = a • M + b • N

def jordan (M N : Mat K) : Mat K := M*N + N*M

omit [Field K] in
lemma Sym.trans (h : Sym M) : Mᵀ = M := by ext i j; exact h j i

omit [Field K] in
lemma Sym.of_trans (h : Mᵀ = M) : Sym M := fun i j => congrArg (fun A : Mat K => A j i) h

lemma Sym.add (hm : Sym M) (hn : Sym N) : Sym (M+N) := by
  apply Sym.of_trans
  rw [transpose_add,hm.trans,hn.trans]

lemma Sym.sub (hm : Sym M) (hn : Sym N) : Sym (M-N) := by
  apply Sym.of_trans
  rw [transpose_sub,hm.trans,hn.trans]

lemma Sym.smul (hm : Sym M) (c : K) : Sym (c • M) := by
  apply Sym.of_trans
  rw [transpose_smul,hm.trans]

lemma Sym.sq (hm : Sym M) : Sym (M*M) := by
  apply Sym.of_trans
  rw [transpose_mul,hm.trans]

lemma Sym.cube (hm : Sym M) : Sym (M*M*M) := by
  apply Sym.of_trans
  rw [transpose_mul,hm.trans,hm.sq.trans,Matrix.mul_assoc]

lemma Sym.jprod (hm : Sym M) (hn : Sym N) : Sym (jordan M N) := by
  apply Sym.of_trans
  rw [jordan,transpose_add,transpose_mul,transpose_mul,hm.trans,hn.trans,add_comm]

lemma Q_transpose (M : Mat K) : Q Mᵀ = Q M := by
  simp only [Q,lin,transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma Q_sub (M N : Mat K) : Q (M-N) = Q M - Q N := by
  rw [sub_eq_add_neg,Q_add,← neg_one_smul K N,Q_scale,map_neg,map_one,neg_one_mul,sub_eq_add_neg]

lemma Q_zero : Q (0 : Mat K) = 0 := by simp [Q,lin]

lemma Q_ne (h : Q M ≠ 0) : M ≠ 0 := fun e => h (e.symm ▸ Q_zero)

lemma G_jordan (M N : Mat K) (hm : Sym M) (hn : Sym N) :
    G (Q M) (Q N) = 2 * Q (jordan M N) := by
  have e : Q (N*M) = Q (M*N) := by
    rw [← Q_transpose (N*M),transpose_mul,hm.trans,hn.trans]
  rw [GQ _ _ hm hn,jordan,Q_add,e]
  ring

lemma Within.first (M N : Mat K) : Within M N M := ⟨1,0,by simp⟩
lemma Within.second (M N : Mat K) : Within M N N := ⟨0,1,by simp⟩
lemma Within.flip (h : Within M N T) : Within N M T := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨b,a,add_comm ..⟩

lemma Within.smul (h : Within M N T) (c : K) : Within M N (c • T) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨c*a,c*b,by rw [smul_add,mul_smul,mul_smul]⟩

lemma Within.add (h : Within M N T) (g : Within M N U) : Within M N (T+U) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨c,d,rfl⟩ := g
  exact ⟨a+c,b+d,by rw [add_smul,add_smul]; abel⟩

lemma Within.sub (h : Within M N T) (g : Within M N U) : Within M N (T-U) := by
  rw [sub_eq_add_neg,← neg_one_smul K U]
  exact h.add (g.smul _)

lemma Within.change (h : Within M N T) {A B : Mat K} (hm : Within A B M)
    (hn : Within A B N) : Within A B T := by
  obtain ⟨a,b,rfl⟩ := h
  exact (hm.smul a).add (hn.smul b)

lemma Within.unscale {c : K} (hc : c ≠ 0) (h : Within M N (c • T)) : Within M N T := by
  have e := h.smul c⁻¹
  rwa [inv_smul_smul₀ hc] at e

lemma Within.plane (h : Within M N T) : Plane (Q M) (Q N) (Q T) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,b,by rw [Q_add,Q_scale,Q_scale]⟩

lemma Within.solve_right {a b : K} (hb : b ≠ 0) (h : T = a • M + b • N) :
    Within M T N := by
  apply Within.unscale hb
  have e := (Within.second M T).sub ((Within.first M T).smul a)
  rw [h,add_sub_cancel_left] at e
  rwa [h]

lemma Within.jordan_closed {A B : Mat K} (hM : Within A B M) (hN : Within A B N)
    (ha : Within A B (A*A)) (hab : Within A B (jordan A B)) (hb : Within A B (B*B)) :
    Within A B (jordan M N) := by
  obtain ⟨a,b,rfl⟩ := hM
  obtain ⟨c,d,rfl⟩ := hN
  have e : jordan (a • A+b • B) (c • A+d • B) =
      (2*a*c) • (A*A) + (a*d+b*c) • jordan A B + (2*b*d) • (B*B) := by
    ext i j
    simp only [jordan,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [e]
  exact ((ha.smul _).add (hab.smul _)).add (hb.smul _)

variable [CharZero K]

theorem Q_injective {M N : Mat K} (hM : Sym M) (hN : Sym N) (e : Q M = Q N) : M = N := by
  ext i j
  have h := congrArg (fun p : P K => pderiv j (pderiv i p)) e
  rw [dQ _ hM,dQ _ hN,two_mul,two_mul,map_add,map_add,dlin,dlin,← two_mul,← two_mul] at h
  exact C_injective Ix K (mul_left_cancel₀ two_ne_zero h)

lemma Within.of_plane (hm : Sym M) (hn : Sym N) (ht : Sym T)
    (h : Plane (Q M) (Q N) (Q T)) : Within M N T := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,Q_injective ht ((hm.smul a).add (hn.smul b))
    (by rw [Q_add,Q_scale,Q_scale,e])⟩

lemma Within.sq_closed {A B : Mat K} (hM : Within A B M)
    (ha : Within A B (A*A)) (hab : Within A B (jordan A B)) (hb : Within A B (B*B)) :
    Within A B (M*M) := by
  apply Within.unscale (two_ne_zero : (2:K) ≠ 0)
  rw [two_smul]
  exact hM.jordan_closed hM ha hab hb

end Heat.Normal
