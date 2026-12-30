module

public import Heat.Pencil.Common

@[expose] public section

/-! A pencil of quadrics, its quadratic products, and changes of basis. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

variable {K : Type} [Field K]

def Plane (A B f : P K) : Prop := ∃ a b : K, f = C a*A + C b*B

def Grid (A B f : P K) : Prop :=
  ∃ F G, Plane A B F ∧ Plane A B G ∧ f = A*F + B*G

structure Pencil (v A B : P K) : Prop where
  degA : A.IsHomogeneous 2
  degB : B.IsHomogeneous 2
  first : A ≠ 0
  second : B ≠ 0
  coprime : IsRelPrime A B
  quartic : Grid A B (L v)
  quadratic : Plane A B (L (L v))

variable {v A B S T f g : P K}

lemma Plane.first (A B : P K) : Plane A B A := ⟨1,0,by simp⟩
lemma Plane.second (A B : P K) : Plane A B B := ⟨0,1,by simp⟩
lemma Plane.zero (A B : P K) : Plane A B 0 := ⟨0,0,by simp⟩

lemma Plane.add (hf : Plane A B f) (hg : Plane A B g) : Plane A B (f+g) := by
  obtain ⟨a,b,rfl⟩ := hf
  obtain ⟨c,d,rfl⟩ := hg
  exact ⟨a+c,b+d,by rw [map_add,map_add]; ring⟩

lemma Plane.sub (hf : Plane A B f) (hg : Plane A B g) : Plane A B (f-g) := by
  obtain ⟨a,b,rfl⟩ := hf
  obtain ⟨c,d,rfl⟩ := hg
  exact ⟨a-c,b-d,by rw [map_sub,map_sub]; ring⟩

lemma Plane.scale (hf : Plane A B f) (k : K) : Plane A B (C k*f) := by
  obtain ⟨a,b,rfl⟩ := hf
  exact ⟨k*a,k*b,by rw [map_mul,map_mul]; ring⟩

lemma Plane.unscale {k : K} (hk : k ≠ 0) (hf : Plane A B (C k*f)) : Plane A B f := by
  have h := hf.scale k⁻¹
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hk,map_one,one_mul] at h

lemma Plane.flip (hf : Plane A B f) : Plane B A f := by
  obtain ⟨a,b,rfl⟩ := hf
  exact ⟨b,a,add_comm ..⟩

lemma Plane.change (hf : Plane A B f) (ha : Plane S T A) (hb : Plane S T B) : Plane S T f := by
  obtain ⟨a,b,rfl⟩ := hf
  exact (ha.scale a).add (hb.scale b)

lemma Plane.degree (hf : Plane A B f) (ha : A.IsHomogeneous 2) (hb : B.IsHomogeneous 2) :
    f.IsHomogeneous 2 := by
  obtain ⟨a,b,rfl⟩ := hf
  exact (ha.C_mul _).add (hb.C_mul _)

lemma Plane.dvd {d : P K} (hf : Plane A B f) (ha : d ∣ A) (hb : d ∣ B) : d ∣ f := by
  obtain ⟨a,b,rfl⟩ := hf
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

lemma Plane.map {F : Type} [Field F] (hf : Plane A B f) (φ : K →+* F) :
    Plane (MvPolynomial.map φ A) (MvPolynomial.map φ B) (MvPolynomial.map φ f) := by
  obtain ⟨a,b,rfl⟩ := hf
  exact ⟨φ a,φ b,by rw [map_add,map_mul,map_mul,map_C,map_C]⟩

lemma Plane.real {A B f : Poly} (hf : Plane (cx A) (cx B) (cx f)) : Plane A B f := by
  obtain ⟨a,b,e⟩ := hf
  have h := congrArg conjP e
  rw [conj_cx,map_add,map_mul,map_mul,conj_cx,conj_cx] at h
  refine ⟨a.re,b.re,inj_cx ?_⟩
  have ea : cx (C a.re) * (2 : P ℂ) = C a + conjP (C a) := by
    rw [conjP,cx,map_C,map_C,← map_add,show a+bar a = (2*a.re:ℝ) from Complex.add_conj _]
    simp [map_ofNat,mul_comm]
  have eb : cx (C b.re) * (2 : P ℂ) = C b + conjP (C b) := by
    rw [conjP,cx,map_C,map_C,← map_add,show b+bar b = (2*b.re:ℝ) from Complex.add_conj _]
    simp [map_ofNat,mul_comm]
  apply mul_right_cancel₀ (by norm_num : (2 : P ℂ) ≠ 0)
  rw [map_add,map_mul,map_mul]
  linear_combination e + h - cx A*ea - cx B*eb

lemma Plane.mul (hf : Plane A B f) (hg : Plane A B g) : Grid A B (f*g) := by
  obtain ⟨a,b,rfl⟩ := hf
  exact ⟨_,_,hg.scale a,hg.scale b,by ring⟩

lemma Grid.add (hf : Grid A B f) (hg : Grid A B g) : Grid A B (f+g) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  obtain ⟨r,s,hr,hs,rfl⟩ := hg
  exact ⟨_,_,hp.add hr,hq.add hs,by ring⟩

lemma Grid.sub (hf : Grid A B f) (hg : Grid A B g) : Grid A B (f-g) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  obtain ⟨r,s,hr,hs,rfl⟩ := hg
  exact ⟨_,_,hp.sub hr,hq.sub hs,by ring⟩

lemma Grid.change (hf : Grid A B f) (ha : Plane S T A) (hb : Plane S T B) : Grid S T f := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  exact (ha.mul (hp.change ha hb)).add (hb.mul (hq.change ha hb))

lemma Grid.map {F : Type} [Field F] (hf : Grid A B f) (φ : K →+* F) :
    Grid (MvPolynomial.map φ A) (MvPolynomial.map φ B) (MvPolynomial.map φ f) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  exact ⟨_,_,hp.map φ,hq.map φ,by rw [map_add,map_mul,map_mul]⟩

lemma Pencil.change (w : Pencil v A B) (hs : Plane A B S) (ht : Plane A B T)
    (ha : Plane S T A) (hb : Plane S T B) : Pencil v S T := by
  have hc : IsRelPrime S T := fun _ h h' => w.coprime (ha.dvd h h') (hb.dvd h h')
  have hS := hs.degree w.degA w.degB
  have hT := ht.degree w.degA w.degB
  have hnS : S ≠ 0 := by
    intro e
    have hu := hc (show T ∣ S from e.symm ▸ dvd_zero _) (dvd_refl _)
    exact two_ne_zero ((hT.totalDegree hu.ne_zero).symm.trans (unit_degree hu))
  have hnT : T ≠ 0 := by
    intro e
    have hu := hc (dvd_refl _) (show S ∣ T from e.symm ▸ dvd_zero _)
    exact two_ne_zero ((hS.totalDegree hu.ne_zero).symm.trans (unit_degree hu))
  exact ⟨hS,hT,hnS,hnT,hc,w.quartic.change ha hb,w.quadratic.change ha hb⟩

lemma Pencil.flip (w : Pencil v A B) : Pencil v B A :=
  w.change (Plane.second _ _) (Plane.first _ _) (Plane.second _ _) (Plane.first _ _)

lemma Pencil.shift (w : Pencil v A B) (k : K) : Pencil v (A+C k*B) B :=
  w.change ⟨1,k,by simp⟩ (Plane.second _ _) ⟨1,-k,by simp⟩ (Plane.second _ _)

lemma Pencil.scale_second (w : Pencil v A B) {k : K} (hk : k ≠ 0) : Pencil v A (C k*B) := by
  refine w.change (Plane.first ..) ((Plane.second _ _).scale k) (Plane.first ..) ?_
  exact ⟨0,k⁻¹,by rw [map_zero,zero_mul,zero_add,← mul_assoc,← map_mul,inv_mul_cancel₀ hk,
    map_one,one_mul]⟩

lemma Pencil.secant (w : Pencil v A B) {r s : K} (h : r ≠ s) :
    Pencil v (A+C r*B) (A+C s*B) := by
  have hb : Plane (A+C r*B) (A+C s*B) B := by
    apply Plane.unscale (sub_ne_zero.mpr h)
    exact ⟨1,-1,by rw [map_one,map_neg,map_one,map_sub]; ring⟩
  exact w.change ⟨1,r,by simp⟩ ⟨1,s,by simp⟩
    (by simpa only [add_sub_cancel_right] using (Plane.first _ _).sub (hb.scale r)) hb

lemma Pencil.linear_independent (w : Pencil v A B) (c : K) : A ≠ C c*B := by
  intro e
  have hu := w.coprime (show B ∣ A from e.symm ▸ dvd_mul_left _ _) (dvd_refl _)
  exact two_ne_zero ((w.degB.totalDegree w.second).symm.trans (unit_degree hu))

lemma Pencil.complexify {v A B : Poly} (w : Pencil v A B) : Pencil (cx v) (cx A) (cx B) := by
  refine ⟨w.degA.map _,w.degB.map _,cx_ne w.first,cx_ne w.second,cx_coprime w.coprime,?_,?_⟩
  · rw [cx,L_map]; exact w.quartic.map _
  · rw [cx,L_map,L_map]; exact w.quadratic.map _

lemma Grid.split (w : Pencil v A B) (hf : f.IsHomogeneous 2)
    (h : Grid A B (A*f + B*g)) : Plane A B f ∧ Plane A B g := by
  obtain ⟨F,G,hF,hG,e⟩ := h
  have hd : B ∣ f-F := by
    apply w.coprime.symm.dvd_of_dvd_mul_left
    exact ⟨G-g,by linear_combination e⟩
  obtain ⟨a,ha⟩ : ∃ a : K, f-F = C a*B := by
    by_cases he : f-F = 0
    · exact ⟨0,by rw [he,map_zero,zero_mul]⟩
    obtain ⟨a,_,ha⟩ := const_of_dvd w.second he hd
      (by rw [(hf.sub (hF.degree w.degA w.degB)).totalDegree he,w.degB.totalDegree w.second])
    exact ⟨a,ha⟩
  have e₁ : f = F + C a*B := by linear_combination ha
  have e₂ : g = G - C a*A := by
    apply mul_left_cancel₀ w.second
    linear_combination e - A*ha
  exact ⟨e₁.symm ▸ hF.add ((Plane.second _ _).scale a),e₂.symm ▸ hG.sub ((Plane.first _ _).scale a)⟩

end Heat.Normal
