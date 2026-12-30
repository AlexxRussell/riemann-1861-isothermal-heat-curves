module

public import Heat.Normal.Generated
public import Heat.Normal.Single

@[expose] public section

/-! Move the sole projective pole to infinity by a real change of basis. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

structure Pullback (A B p q : Poly) (m : ℕ) where
  order : ℕ
  num : Poly
  generated : Generated A B order num
  equality : p * B^order = q^m * num
  divides : B^order ∣ q^m

structure PolynomialPair (v p q : Poly) where
  degree : ℕ
  A : Poly
  B : Poly
  degA : A.IsHomogeneous degree
  degB : B.IsHomogeneous degree
  positive : 0 < degree
  den : B ≠ 0
  num : A ≠ 0
  coprime : IsRelPrime A B
  first : Pullback A B p q 2
  second : Pullback A B v q 3
  first_pos : 0 < first.order

lemma Presentation.to_pullback {A B H D p q : Poly} {m : ℕ} {r : RatFunc ℝ}
    (h : Presentation A B p (q^m) r) (hc : IsRelPrime A B)
    (ha : Generated H D 1 A) (hb : Generated H D 1 B)
    (hd : ∃ c : ℝ, c ≠ 0 ∧ binaryEval r.denom (height r) A B = C c * D^height r) :
    ∃ u : Pullback H D p q m, u.order = height r := by
  obtain ⟨c,hc',he⟩ := hd
  have hg := (ha.binary hb r.num (height r)).scale c⁻¹
  have hdv := h.dvd hc
  rw [he] at hdv
  refine ⟨⟨_,_,hg,?_,(dvd_mul_left _ _).trans hdv⟩,rfl⟩
  calc
    _ = C c⁻¹ * (p * (C c * D^height r)) := by
      rw [← mul_assoc,mul_right_comm,← mul_assoc,← map_mul,inv_mul_cancel₀ hc',map_one,one_mul,mul_comm]
    _ = _ := by rw [← he,h.eqn]; ring

theorem PrimitivePair.polynomial {v p q : Poly} (u : PrimitivePair v p q)
    (hp : ∀ a : ℝ, p ≠ C a * q^2)
    (h : ∀ t s, u.support t → u.support s → t = s) : Nonempty (PolynomialPair v p q) := by
  have hn := u.first_positive hp
  rcases u.real_support hp h with h | ⟨c,h⟩
  · obtain ⟨f,hf⟩ := u.first_eq.to_pullback u.coprime (Generated.first _ _) (Generated.second _ _)
      (infinite_den (fun t e => h t (Or.inl e)) _ _)
    obtain ⟨g,_⟩ := u.second_eq.to_pullback u.coprime (Generated.first _ _) (Generated.second _ _)
      (infinite_den (fun t e => h t (Or.inr e)) _ _)
    have ha : u.A ≠ 0 := by simpa using u.independent 0
    exact ⟨⟨u.degree,u.A,u.B,u.degA,u.degB,u.positive,u.den,ha,u.coprime,f,g,hf.symm ▸ hn⟩⟩
  · let D := u.A - C c * u.B
    have hd : D ≠ 0 := sub_ne_zero.mpr (u.independent c)
    have hdeg : D.IsHomogeneous u.degree := u.degA.sub (u.degB.C_mul c)
    have he : D + C c * u.B = u.A := sub_add_cancel _ _
    have hcop : IsRelPrime u.B D := by
      intro f hb hD
      exact u.coprime (he ▸ dvd_add hD (dvd_mul_of_dvd_right hb _)) hb
    have ha : Generated u.B D 1 u.A :=
      he ▸ (Generated.second u.B D).add ((Generated.first u.B D).scale c)
    have hb := Generated.first u.B D
    obtain ⟨f,hf⟩ := u.first_eq.to_pullback u.coprime ha hb
      (finite_den (fun t e => h t (Or.inl e)) _ _ u.den)
    obtain ⟨g,_⟩ := u.second_eq.to_pullback u.coprime ha hb
      (finite_den (fun t e => h t (Or.inr e)) _ _ u.den)
    exact ⟨⟨u.degree,u.B,D,u.degB,hdeg,u.positive,hd,u.den,hcop,f,g,hf.symm ▸ hn⟩⟩

lemma Pullback.degree_bound {A B p q : Poly} {d m : ℕ} (u : Pullback A B p q m)
    (hb : B.IsHomogeneous d) (hn : B ≠ 0) (hq : q.IsHomogeneous 2) (hnq : q ≠ 0) :
    d * u.order ≤ 2*m := by
  have e := totalDegree_le_of_dvd_of_isDomain u.divides (pow_ne_zero m hnq)
  rwa [(hb.pow _).totalDegree (pow_ne_zero _ hn),(hq.pow _).totalDegree (pow_ne_zero _ hnq)] at e

lemma Pullback.rescaled {A B p q D : Poly} {m : ℕ} (u : Pullback A B p q m)
    (h : q = D*B) (hq : q ≠ 0) (hm : u.order ≤ m) : Generated (D*A) q m p := by
  have he : p = D^u.order * u.num * q^(m-u.order) := by
    apply mul_left_cancel₀ (pow_ne_zero u.order hq)
    calc
      _ = D^u.order * (p * B^u.order) := by nth_rw 1 [h]; rw [mul_pow]; ring
      _ = _ := by
        rw [u.equality]
        conv_lhs => rhs; lhs; rw [show m = u.order + (m-u.order) from
          (Nat.add_sub_of_le hm).symm,pow_add]
        ring
  have hgen := u.generated.rescale D
  rw [← h] at hgen
  have h' := hgen.mul ((Generated.second (D*A) q).pow (m-u.order))
  rwa [Nat.add_sub_of_le hm,← he] at h'

lemma Pullback.linear {A B p q : Poly} {m : ℕ} (u : Pullback A B p q m)
    (hm : u.order ≤ 1) :
    ∃ a b : ℝ, p * B = q^m * (C a*A + C b*B) := by
  rcases hm.eq_or_lt with he | he
  · have hg := u.generated
    have h := u.equality
    rw [he] at hg
    obtain ⟨a,b,he'⟩ := hg.linear
    exact ⟨a,b,by rw [he,pow_one,he'] at h; exact h⟩
  · have hg := u.generated
    have h := u.equality
    have hz := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp he).le
    rw [hz] at hg
    obtain ⟨a,ha⟩ := hg
    rw [hz,pow_zero,mul_one,ha] at h
    exact ⟨0,a,by rw [h,map_zero,zero_mul,zero_add,mul_assoc]⟩

end Heat.Normal
