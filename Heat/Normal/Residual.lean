module

public import Heat.Normal.Cases
public import Heat.Normal.Exceptional

@[expose] public section

/-! Only a double line with cubic parameter can evade the two principal rules. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def CubicCase (v p q : Poly) : Prop :=
  ∃ (l F : Poly) (a b c d : ℝ), l.IsHomogeneous 1 ∧ F.IsHomogeneous 3 ∧
    l ≠ 0 ∧ ¬ l ∣ F ∧ a ≠ 0 ∧ b ≠ 0 ∧ q = C a * l^2 ∧ p = l*F ∧
      v = C b * F^2 + C c * (F*l^3) + C d * l^6

lemma rebase_first {A B F D : Poly} {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hb : Generated F D 1 B) (he : F = C a * (C c*A + C b*B)) : Generated F D 1 A := by
  have h₁ := (Generated.first F D).scale a⁻¹
  have h₂ := hb.scale (-b)
  have e : C c⁻¹ * (C a⁻¹ * F + C (-b)*B) = A := by
    rw [he,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul,map_neg,neg_mul,
      add_neg_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  exact e ▸ (h₁.add h₂).scale c⁻¹

lemma normalize_quartic {p q B U l : Poly} {a b : ℝ} (hb : b ≠ 0)
    (hB : B ≠ 0) (he : p*B = q^2*U) (hf : q = C a*l^2) (hg : B = C b*l^3) :
    p = l * (C (a^2/b)*U) := by
  apply mul_right_cancel₀ hB
  rw [he,hf,hg]
  have hc : (C (a^2/b)*C b : Poly) = C a^2 := by
    rw [← map_mul,div_mul_cancel₀ _ hb,map_pow]
  linear_combination -l^4*U*hc

lemma normalize_sextic {v q B U l : Poly} {a b : ℝ} (hb : b ≠ 0)
    (hB : B ≠ 0) (he : v*B^2 = q^3*U) (hf : q = C a*l^2) (hg : B = C b*l^3) :
    v = C (a^3/b^2)*U := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hB)
  rw [he,hf,hg]
  have hc : (C (a^3/b^2)*C b^2 : Poly) = C a^3 := by
    rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ hb),map_pow]
  linear_combination -l^6*U*hc

lemma no_quadratic_term {p q v F l : Poly} {a c d : ℝ} (ha : a ≠ 0)
    (hq : q = C a*l^2) (hp : p = l*F)
    (hv : v = C c*(F*l^3) + C d*l^6) : R5 v p q := by
  refine ⟨c/a,d/a^3,?_⟩
  rw [hv,hq,hp]
  have h1 : (C (c/a)*C a : Poly) = C c := by rw [← map_mul,div_mul_cancel₀ _ ha]
  have h2 : (C (d/a^3)*C a^3 : Poly) = C d := by
    rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ ha)]
  linear_combination -F*l^3*h1 - l^6*h2

lemma PolynomialPair.residual {v p q : Poly} (u : PolynomialPair v p q)
    (hp : ∀ c : ℝ, p ≠ C c*q^2)
    (hq : q.IsHomogeneous 2) (hn : q ≠ 0) {l : Poly} {a b : ℝ}
    (hl : l.IsHomogeneous 1) (hnl : l ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : q = C a*l^2) (hg : u.B = C b*l^3) : R5 v p q ∨ CubicCase v p q := by
  have h3 : u.degree = 3 := (u.degB.totalDegree u.den).symm.trans
    ((show u.B.IsHomogeneous 3 from hg.symm ▸ (hl.pow 3).C_mul b).totalDegree u.den)
  have h₁ := u.first.degree_bound u.degB u.den hq hn
  have h₂ := u.second.degree_bound u.degB u.den hq hn
  rw [h3] at h₁ h₂
  have hle : u.first.order ≤ 1 := by omega
  by_cases hor : u.second.order ≤ 1
  · exact Or.inl (u.linear hp hle hor)
  obtain ⟨c,d,he⟩ := u.first.linear hle
  have hc : c ≠ 0 := by
    intro h
    apply hp d
    apply mul_right_cancel₀ u.den
    rw [he,h,map_zero,zero_mul,zero_add]
    ring
  let F := C (a^2/b)*(C c*u.A + C d*u.B)
  have ep : p = l*F := normalize_quartic hb u.den he hf hg
  have hF : F.IsHomogeneous 3 := by
    have h := ((u.degA.C_mul c).add (u.degB.C_mul d)).C_mul (a^2/b)
    rw [h3] at h
    exact h
  have hb' : Generated F (l^3) 1 u.B :=
    hg.symm ▸ (Generated.second F _).scale b
  have ha' : Generated F (l^3) 1 u.A := rebase_first (div_ne_zero (pow_ne_zero 2 ha) hb) hc hb'
    (show F = C (a^2/b) * (C c*u.A+C d*u.B) from rfl)
  have hdiv : ¬ l ∣ F := by
    intro hd
    obtain ⟨x,y,e⟩ := ha'.linear
    have hla : l ∣ u.A := by
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right hd _)
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
    have hlb : l ∣ u.B := by
      rw [hg]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
    exact one_ne_zero ((hl.totalDegree hnl).symm.trans (unit_degree (u.coprime hla hlb)))
  have hv : Generated F (l^3) 2 v := by
    have he' := u.second.equality
    have hs := u.second.generated
    have ho : u.second.order = 2 := by omega
    rw [ho] at he' hs
    exact (normalize_sextic hb u.den he' hf hg).symm ▸ (hs.change ha' hb').scale (a^3/b^2)
  obtain ⟨x,y,z,ev⟩ := hv.quadratic
  rw [← pow_mul,show 3*2 = 6 from rfl] at ev
  by_cases hx : x = 0
  · rw [hx,map_zero,zero_mul,zero_add] at ev
    exact Or.inl (no_quadratic_term ha hf ep ev)
  exact Or.inr ⟨l,F,a,x,y,z,hl,hF,hnl,hdiv,ha,hx,hf,ep,ev⟩

theorem PolynomialPair.alternatives {v p q : Poly} (u : PolynomialPair v p q)
    (hv : v.IsHomogeneous 6) (hp : ∀ c : ℝ, p ≠ C c*q^2)
    (hq : q.IsHomogeneous 2) (hn : q ≠ 0) :
    SixFamilies v ∨ R4 v p q ∨ R5 v p q ∨ CubicCase v p q := by
  by_cases h : u.first.order ≤ 1 ∧ u.second.order ≤ 1
  · exact Or.inr (Or.inr (Or.inl (u.linear hp h.1 h.2)))
  have hd : u.B^2 ∣ q^3 := by
    by_cases h' : 2 ≤ u.first.order
    · exact ((pow_dvd_pow _ h').trans u.first.divides).trans (pow_dvd_pow _ (by decide))
    exact (pow_dvd_pow _ (show 2 ≤ u.second.order by omega)).trans u.second.divides
  rcases polar_denominator u.den hq hn hd with hd | ⟨_,_,_,hl,hnl,ha,hb,hf,hg⟩
  · exact (u.of_dvd hv hq hn hd).imp_right Or.inl
  exact Or.inr (Or.inr (u.residual hp hq hn hl hnl ha hb hf hg))

theorem rational_alternatives {v : Poly} (hv : v.IsHomogeneous 6) (had : Admissible v) :
    SixFamilies v ∨ R4 v (L v) (L (L v)) ∨ R5 v (L v) (L (L v)) ∨
      CubicCase v (L v) (L (L v)) := by
  by_cases h : dependentQuartic (lap v)
  · exact Or.inl (exceptional hv h).direct
  have hn : L (L v) ≠ 0 := fun e => h (Or.inl e)
  have hp : ∀ c : ℝ, L v ≠ C c*L (L v)^2 := fun c e => h (Or.inr ⟨c,e⟩)
  have hq : (L (L v)).IsHomogeneous 2 := lap_homogeneous (lap_homogeneous hv)
  obtain ⟨r⟩ := rational_pair v hv had h
  obtain ⟨u⟩ := r.primitive
  by_cases hs : ∀ t s, u.support t → u.support s → t = s
  · obtain ⟨f⟩ := u.polynomial hp hs
    exact f.alternatives hv hp hq hn
  push Not at hs
  obtain ⟨t,s,ht,hs,hne⟩ := hs
  exact Or.inl (u.binary hv hq hn ht hs hne)

end Heat.Normal
