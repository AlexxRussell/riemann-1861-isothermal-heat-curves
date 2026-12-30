module

public import Heat.Mixed.Classification

@[expose] public section

/-! A common factor of two independent quadrics forces the binary case. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

lemma homogeneous_linear {l : Poly} (h : l.totalDegree = 1) (h₀ : l.coeff 0 = 0) :
    l.IsHomogeneous 1 := by
  intro d hd
  have hn : d ≠ 0 := by rintro rfl; contradiction
  have hle : d.degree ≤ 1 := (le_totalDegree (mem_support_iff.mpr hd)).trans_eq h
  have hzero : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp hn
  have e : d.degree = 1 := by omega
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using e

lemma linear_divisor {l m : Poly} (h : l.totalDegree = 1) (hl : l ≠ 0)
    (hm : m ≠ 0) (he : (l*m).IsHomogeneous 2) : l.IsHomogeneous 1 ∧ m.IsHomogeneous 1 := by
  have hd := he.totalDegree (mul_ne_zero hl hm)
  rw [totalDegree_mul_of_isDomain hl hm,h] at hd
  have h₀ : constantCoeff (l*m) = 0 := he.coeff_eq_zero (d := 0) (by simp)
  rw [map_mul,constantCoeff_eq,constantCoeff_eq] at h₀
  rcases mul_eq_zero.mp h₀ with e | e
  · have h₁ := homogeneous_linear h e
    exact ⟨h₁,homogeneous_quotient (n := 1) h₁ hl (by rwa [mul_comm])⟩
  have h₂ := homogeneous_linear (show m.totalDegree = 1 by omega) e
  exact ⟨homogeneous_quotient (n := 1) h₂ hm he,h₂⟩

lemma common_line {H q : Poly} (hH : H.IsHomogeneous 2) (hq : q.IsHomogeneous 2)
    (hn : q ≠ 0) (hi : ∀ c : ℝ, H ≠ C c*q) (hc : ¬IsRelPrime H q) :
    ∃ (l m n : Poly), l.IsHomogeneous 1 ∧ m.IsHomogeneous 1 ∧ n.IsHomogeneous 1 ∧
      l ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧ H = l*m ∧ q = l*n := by
  have hnh : H ≠ 0 := by simpa using hi 0
  rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hnh] at hc
  push Not at hc
  obtain ⟨l,hlh,hlq,hp⟩ := hc
  have hd : l.totalDegree = 1 := by
    have hpos := prime_degree hp
    by_contra he
    obtain ⟨a,_,ea⟩ := const_of_dvd hp.ne_zero hnh hlh
      (by rw [hH.totalDegree hnh]; omega)
    obtain ⟨b,hb,eb⟩ := const_of_dvd hp.ne_zero hn hlq
      (by rw [hq.totalDegree hn]; omega)
    apply hi (a/b)
    rw [ea,eb,← mul_assoc,← map_mul,div_mul_cancel₀ _ hb]
  obtain ⟨m,rfl⟩ := hlh
  obtain ⟨n,rfl⟩ := hlq
  have hm := right_ne_zero_of_mul hnh
  have hn' := right_ne_zero_of_mul hn
  obtain ⟨h₁,h₂⟩ := linear_divisor hd hp.ne_zero hm hH
  exact ⟨l,m,n,h₁,h₂,(linear_divisor hd hp.ne_zero hn' hq).2,hp.ne_zero,hm,hn',rfl,rfl⟩

lemma Generated.take_factor {l m n f : Poly} {k : ℕ} (h : Generated (l*m) (l*n) k f) :
    ∃ F, Generated m n k F ∧ f = l^k * F := by
  induction k generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨_,Generated.const m n a,by simp⟩
  | succ k ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := h
    obtain ⟨U,hU,rfl⟩ := ih hp
    obtain ⟨V,hV,rfl⟩ := ih hq
    exact ⟨m*U+n*V,⟨U,V,hU,hV,rfl⟩,by rw [pow_succ]; ring⟩

lemma linear_square_unit {l : Poly} (hl : l.IsHomogeneous 1) (hn : l ≠ 0) :
    IsUnit (L (l^2)) := by
  obtain ⟨A,t,ha,ht,he⟩ := linear_to_axis hl hn
  have e : rotate A (L (l^2)) = C (2*t^2) := by
    rw [← L_rotate A ha,map_pow,he,mul_pow,← map_pow,L_scale,L_sq,L_z]
    simp [G,z,map_mul,map_ofNat,mul_comm]
  have e' := congrArg (rotate (Aᵀ)) e
  rw [rotate_mul,show A*Aᵀ = 1 from ha,rotate_one,rotate_C] at e'
  rw [e']
  exact (isUnit_iff_ne_zero.mpr (by positivity : 2*t^2 ≠ 0)).map _

lemma line_divides {l f : Poly} (hl : l.IsHomogeneous 1) (hn : l ≠ 0)
    (h : l ∣ L (l^2*f)) : l ∣ f := by
  rw [L_mul,G_sq] at h
  have e : l ∣ 2*(2*l*G l f) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have e' : l ∣ l^2*L f := dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _
  have hd := dvd_sub (dvd_sub h e') e
  rw [add_sub_cancel_right,add_sub_cancel_right] at hd
  exact (linear_square_unit hl hn).dvd_mul_left.mp hd

lemma direction_linear (w : Ix → ℝ) {f : Poly} (hf : f.IsHomogeneous 1) :
    directional w (directional w f) = 0 := by
  have e : directional w f = C (∑ i, w i*eval (axis i) f) := by
    simp only [directional,linear_axis hf,map_sum,map_mul]
  rw [e]
  exact Fixed.const _ _

lemma fixed_factor_of_two_lines {w : Ix → ℝ} {l f : Poly} (hl : l.IsHomogeneous 1)
    (hf : f.IsHomogeneous 1) (hn : f ≠ 0) (h : Fixed w (l*f)) : Fixed w l := by
  unfold Fixed at *
  rw [dir_mul] at h
  have e := congrArg (directional w) h
  have hsum (p q : Poly) : directional w (p+q) = directional w p + directional w q := by
    simp only [directional,map_add,mul_add,Finset.sum_add_distrib]
  rw [hsum,dir_mul,dir_mul,direction_linear w hl,direction_linear w hf,zero_mul,mul_zero,
    zero_add,add_zero,← two_mul,show directional w 0 = 0 by simp [directional]] at e
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left two_ne_zero) with hl' | hf'
  · exact hl'
  rw [hf',mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hn

theorem common_binary {v H q : Poly} (hv : v.IsHomogeneous 6)
    (hH : H.IsHomogeneous 2) (hq : q.IsHomogeneous 2)
    (hn : q ≠ 0) (hi : ∀ c : ℝ, H ≠ C c*q) (hc : ¬IsRelPrime H q)
    (hp : Generated H q 2 (L v)) (hg : Generated H q 3 v) (he : L (L v) = q) :
    SixFamilies v := by
  obtain ⟨l,m,n,hl,hm,hn',hnl,hnm,hnn,rfl,rfl⟩ := common_line hH hq hn hi hc
  obtain ⟨F,hF,eF⟩ := hg.take_factor
  obtain ⟨G,hG,eG⟩ := hp.take_factor
  obtain ⟨w,hw,hwm,hwn⟩ := two_affine m n (hm.totalDegree hnm) (hn'.totalDegree hnn)
  have hlG : l ∣ L (l^2*G) := by rw [← eG,he]; exact dvd_mul_right _ _
  obtain ⟨g,hg'⟩ := line_divides hl hnl hlG
  have hng : g ≠ 0 := by
    intro h
    rw [eG,hg',h,mul_zero,mul_zero,L_zero] at he
    exact hn he.symm
  have hdg : g.IsHomogeneous 1 := by
    apply homogeneous_quotient hl hnl
    rw [mul_comm,← hg']
    exact hG.homogeneous hm hn'
  have hwl := fixed_factor_of_two_lines hl hdg hng (hg' ▸ hG.fixed hwm hwn)
  exact fixed_binary hv hw (eF.symm ▸ (hwl.pow 3).mul (hF.fixed hwm hwn))

end Heat.Normal
