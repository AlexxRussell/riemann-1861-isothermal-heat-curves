module

public import Heat.Normal.Complex
public import Heat.Normal.Poles

@[expose] public section

/-! Complexification of a primitive real pencil. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

abbrev cx : Poly →+* P ℂ := MvPolynomial.map Complex.ofRealHom
abbrev conjP : P ℂ →+* P ℂ := MvPolynomial.map bar

lemma inj_cx : Function.Injective cx :=
  MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective

@[simp] lemma conj_cx (f : Poly) : conjP (cx f) = cx f := by
  have e : bar.comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r
    simp [bar]
  rw [conjP,cx,map_map,e]

lemma cx_ne {f : Poly} (h : f ≠ 0) : cx f ≠ 0 :=
  fun e => h (inj_cx (e.trans (map_zero cx).symm))

lemma cx_parts (p : P ℂ) : ∃ f g : Poly, p = cx f + C Complex.I * cx g := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c.re, C c.im, ?_⟩
    simp only [cx,map_C,Complex.ofRealHom_eq_coe,← map_mul,← map_add]
    rw [mul_comm Complex.I, Complex.re_add_im]
  | add p q hp hq =>
    obtain ⟨f,g,rfl⟩ := hp
    obtain ⟨j,k,rfl⟩ := hq
    exact ⟨f+j,g+k,by rw [map_add,map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨f,g,rfl⟩ := hp
    refine ⟨f * X i,g * X i,?_⟩
    simp only [cx,map_mul,map_X]; ring

lemma cx_norm (p : P ℂ) : ∃ f : Poly, cx f = p * conjP p := by
  obtain ⟨f,g,rfl⟩ := cx_parts p
  have hi : (C Complex.I : P ℂ)^2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hc : conjP (C Complex.I) = -C Complex.I := by simp [conjP,bar]
  refine ⟨f^2 + g^2,?_⟩
  rw [map_add,map_pow,map_pow,map_add,map_mul,hc,conj_cx,conj_cx]
  linear_combination (cx g)^2 * hi

lemma cx_norm_dvd (p : P ℂ) (f : Poly) (e : cx f = p * conjP p)
    {A : Poly} (ha : p ∣ cx A) : f ∣ A^2 := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,hb⟩ := cx_norm a
  refine ⟨b,inj_cx ?_⟩
  have h' := congrArg conjP h
  rw [conj_cx,map_mul] at h'
  rw [map_mul,map_pow,e,hb,pow_two]
  conv_lhs => lhs; rw [h]
  conv_lhs => rhs; rw [h']
  ring

theorem cx_coprime {A B : Poly} (h : IsRelPrime A B) : IsRelPrime (cx A) (cx B) := by
  intro p ha hb
  obtain ⟨f,e⟩ := cx_norm p
  have hu := (h.pow (cx_norm_dvd p f e ha) (cx_norm_dvd p f e hb)).map cx
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem cx_independent {A B : Poly} (hb : B ≠ 0) (hi : ∀ c : ℝ, A ≠ C c * B)
    (t : ℂ) : cx A ≠ C t * cx B := by
  intro he
  have e := congrArg conjP he
  rw [conj_cx,map_mul,conj_cx,he] at e
  have hc := mul_right_cancel₀ (cx_ne hb) e.symm
  rw [conjP,map_C] at hc
  have ct : bar t = t := C_injective Ix ℂ hc
  obtain ⟨c,rfl⟩ := Complex.conj_eq_iff_real.mp ct
  apply hi c
  apply inj_cx
  rw [map_mul,he,cx,map_C,Complex.ofRealHom_eq_coe]

end Heat.Normal
