module

public import Heat.Normal.Binary
public import Heat.Normal.Denominator

@[expose] public section

/-! The quadratic pencil and mixed-product alternatives in the five-rule reduction. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def R4 (v p q : Poly) : Prop :=
  ∃ H : Poly, H.IsHomogeneous 2 ∧ (∀ c : ℝ, H ≠ C c * q) ∧
    Generated H q 2 p ∧ Generated H q 3 v

def R5 (v p q : Poly) : Prop := ∃ a b : ℝ, v = C a * (q*p) + C b * q^3

lemma Generated.change {A B H D f : Poly} {m : ℕ} (hf : Generated A B m f)
    (ha : Generated H D 1 A) (hb : Generated H D 1 B) : Generated H D m f := by
  induction m generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := hf
    exact Generated.const _ _ _
  | succ m ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    have e := (ha.mul (ih hp)).add (hb.mul (ih hq))
    rwa [Nat.one_add] at e

lemma Generated.homogeneous {A B f : Poly} {m n : ℕ}
    (hf : Generated A B m f) (ha : A.IsHomogeneous n) (hb : B.IsHomogeneous n) :
    f.IsHomogeneous (n*m) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := hf
    rw [Nat.mul_zero]; exact isHomogeneous_C _ _
  | succ m ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    rw [Nat.mul_succ,Nat.add_comm]
    exact (ha.mul (ih hp)).add (hb.mul (ih hq))

variable {v p q : Poly}

lemma PolynomialPair.linear {v p q : Poly} (u : PolynomialPair v p q)
    (hp : ∀ c : ℝ, p ≠ C c*q^2) (h₁ : u.first.order ≤ 1) (h₂ : u.second.order ≤ 1) :
    R5 v p q := by
  obtain ⟨a,b,e⟩ := u.first.linear h₁
  obtain ⟨c,d,f⟩ := u.second.linear h₂
  have ha : a ≠ 0 := by
    intro he
    apply hp b
    apply mul_right_cancel₀ u.den
    rw [e,he,map_zero,zero_mul,zero_add]
    ring
  refine ⟨c/a,d-(c/a)*b,?_⟩
  apply mul_right_cancel₀ u.den
  rw [f,map_sub,map_mul]
  have he : C (c/a)*C a = (C c : Poly) := by rw [← map_mul,div_mul_cancel₀ _ ha]
  linear_combination -C (c/a)*q*e - q^3*u.A*he

lemma PolynomialPair.quadratic (u : PolynomialPair v p q)
    (hq : q.IsHomogeneous 2) (hn : q ≠ 0) (hd : u.B ∣ q)
    (h₁ : u.first.order ≤ 2) (h₂ : u.second.order ≤ 3) : R4 v p q := by
  obtain ⟨D,hD⟩ := hd
  rw [mul_comm] at hD
  have hnD : D ≠ 0 := left_ne_zero_of_mul (hD ▸ hn : D*u.B ≠ 0)
  refine ⟨D*u.A,?_,?_,u.first.rescaled hD hn h₁,u.second.rescaled hD hn h₂⟩
  · apply homogeneous_quotient u.degB u.den
    rw [mul_right_comm,← hD]
    exact hq.mul u.degA
  intro c he
  have h : u.A = C c*u.B := by
    apply mul_left_cancel₀ hnD
    rw [he,mul_left_comm D,← hD]
  have hu := u.coprime (show u.B ∣ u.A from h.symm ▸ dvd_mul_left _ _) (dvd_refl _)
  exact u.positive.ne' ((u.degB.totalDegree u.den).symm.trans (unit_degree hu))

lemma PolynomialPair.double (u : PolynomialPair v p q)
    (hv : v.IsHomogeneous 6) (hd : u.degree = 1) (c : ℝ) (he : q = C c * u.B^2) :
    SixFamilies v := by
  obtain ⟨w,hw,ha,hb⟩ := two_affine u.A u.B
    ((u.degA.totalDegree u.num).trans hd) ((u.degB.totalDegree u.den).trans hd)
  have hq : Fixed w q := he.symm ▸ (hb.pow 2).scale c
  apply fixed_binary hv hw
  apply Fixed.cancel _ (hb.pow u.second.order) (pow_ne_zero _ u.den)
  rw [u.second.equality]
  exact (hq.pow _).mul (u.second.generated.fixed ha hb)

lemma PolynomialPair.of_dvd (u : PolynomialPair v p q)
    (hv : v.IsHomogeneous 6) (hq : q.IsHomogeneous 2) (hn : q ≠ 0) (hd : u.B ∣ q) :
    SixFamilies v ∨ R4 v p q := by
  by_cases h₁ : u.first.order ≤ 2
  · by_cases h₂ : u.second.order ≤ 3
    · exact Or.inr (u.quadratic hq hn hd h₁ h₂)
    have hd' := u.second.degree_bound u.degB u.den hq hn
    have h1 : u.degree = 1 := by
      have hle := Nat.mul_le_mul_left u.degree (show 4 ≤ u.second.order by omega)
      have hp := u.positive
      omega
    obtain ⟨a,ha⟩ := excessive_denominator u.den (h1 ▸ u.degB) hq hn hd
      ((pow_dvd_pow _ (show 3+1 ≤ u.second.order by omega)).trans u.second.divides)
    exact Or.inl (u.double hv h1 a ha)
  have hd' := u.first.degree_bound u.degB u.den hq hn
  have h1 : u.degree = 1 := by
    have hle := Nat.mul_le_mul_left u.degree (show 3 ≤ u.first.order by omega)
    have hp := u.positive
    omega
  obtain ⟨a,ha⟩ := excessive_denominator u.den (h1 ▸ u.degB) hq hn hd
    ((pow_dvd_pow _ (show 2+1 ≤ u.first.order by omega)).trans u.first.divides)
  exact Or.inl (u.double hv h1 a ha)

end Heat.Normal
