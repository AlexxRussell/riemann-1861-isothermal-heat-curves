module

public import Heat.Pencil.Span

@[expose] public section

/-! Elementary real normal forms of a binary cubic. A repeated root of the
quadratic recurrence gives a tangent. Distinct roots give a real or conjugate
pair of cubes. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def bin3 {K : Type} [Field K] (X Y : P K) (a b c d : K) :=
  C a*X^3 + C (3*b)*(X^2*Y) + C (3*c)*(X*Y^2) + C d*Y^3

def tangentForm (v : Poly) : Prop :=
  ∃ (A B : Poly) (a b : ℝ), Pencil v A B ∧ v = C a*A^3 + C b*(A^2*B)

def realCubes (v : Poly) : Prop :=
  ∃ (A B : Poly) (a b : ℝ), Pencil v A B ∧ a ≠ 0 ∧ b ≠ 0 ∧ v = C a*A^3 + C b*B^3

def conjugateCubes (v : Poly) : Prop :=
  ∃ (A B : Poly) (a b : ℂ), Pencil v A B ∧ Generated A B 3 v ∧ a ≠ 0 ∧ b ≠ 0 ∧
    cx v = C a*(cx A + C Complex.I*cx B)^3 + C b*(cx A - C Complex.I*cx B)^3

def CubicForms (v : Poly) : Prop := tangentForm v ∨ realCubes v ∨ conjugateCubes v

section Recurrence
variable {K : Type} [Field K] {a b c d p q r s : K}

lemma recurrence [CharZero K] (h : a*c-b^2 ≠ 0)
    (hp : p = (a*d-b*c)/(2*(a*c-b^2))) (hq : q = (b*d-c^2)/(a*c-b^2)) :
    c = 2*p*b-q*a ∧ d = 2*p*c-q*b := by
  have e := (eq_div_iff (mul_ne_zero two_ne_zero h)).mp hp
  have f := (eq_div_iff h).mp hq
  constructor
  · apply mul_right_cancel₀ h
    linear_combination -b*e+a*f
  · apply mul_right_cancel₀ h
    linear_combination -c*e+b*f

lemma tangent_identity (X Y : P K)
    (hc : c = 2*p*b-p^2*a) (hd : d = 2*p*c-p^2*b) :
    bin3 X Y a b c d = C a*(X+C p*Y)^3 + C (3*(b-a*p))*((X+C p*Y)^2*Y) := by
  rw [hd,hc,bin3]
  simp only [map_mul,map_sub,map_pow,map_ofNat]
  ring

lemma secant_identity (X Y : P K) (h : a*c-b^2 ≠ 0)
    (hc : c = 2*p*b-q*a) (hd : d = 2*p*c-q*b)
    (hr : r^2 = 2*p*r-q) (hs : s^2 = 2*p*s-q) (hn : r ≠ s) :
    ∃ l m : K, l ≠ 0 ∧ m ≠ 0 ∧
      bin3 X Y a b c d = C l*(X+C r*Y)^3 + C m*(X+C s*Y)^3 := by
  let l := (b-a*s)/(r-s)
  let m := a-l
  have e : a = l+m := by unfold m; ring
  have f : b = l*r+m*s := by
    unfold m
    have g : l*(r-s) = b-a*s := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
    linear_combination -g
  have g : c = l*r^2+m*s^2 := by rw [hc,hr,hs,e,f]; ring
  have k : d = l*r^3+m*s^3 := by
    rw [hd,g,f]
    linear_combination -l*r*hr - m*s*hs
  have hz : l*m*(r-s)^2 ≠ 0 := by
    rw [e,f,g] at h
    convert h using 1
    ring
  refine ⟨l,m,left_ne_zero_of_mul (left_ne_zero_of_mul hz),
    right_ne_zero_of_mul (left_ne_zero_of_mul hz),?_⟩
  rw [bin3,e,f,g,k]
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

end Recurrence

lemma cx_bin3 (A B : Poly) (a b c d : ℝ) :
    cx (bin3 A B a b c d) = bin3 (cx A) (cx B) (a:ℂ) (b:ℂ) (c:ℂ) (d:ℂ) := by
  simp [cx,bin3,map_ofNat]

lemma classify_regular {v A B : Poly} (w : Pencil v A B)
    {a b c d : ℝ} (e : v = bin3 A B a b c d) (h : a*c-b^2 ≠ 0) : CubicForms v := by
  let p := (a*d-b*c)/(2*(a*c-b^2))
  let q := (b*d-c^2)/(a*c-b^2)
  obtain ⟨hc,hd⟩ := recurrence h (rfl : p = _) (rfl : q = _)
  rcases lt_trichotomy (p^2) q with hlt | he | hgt
  · let t := Real.sqrt (q-p^2)
    have ht : 0 < t := Real.sqrt_pos_of_pos (sub_pos.mpr hlt)
    have ht' : t^2 = q-p^2 := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    let r : ℂ := p + Complex.I*t
    let s : ℂ := p - Complex.I*t
    have hr : r^2 = 2*(p:ℂ)*r-q := by
      unfold r
      have hte : (t:ℂ)^2 = (q:ℂ)-(p:ℂ)^2 := by exact_mod_cast ht'
      linear_combination (t:ℂ)^2 * Complex.I_sq - hte
    have hs : s^2 = 2*(p:ℂ)*s-q := by
      unfold s
      have hte : (t:ℂ)^2 = (q:ℂ)-(p:ℂ)^2 := by exact_mod_cast ht'
      linear_combination (t:ℂ)^2 * Complex.I_sq - hte
    have hn : r ≠ s := by
      intro he
      have hi := congrArg Complex.im he
      simp [r,s] at hi
      linarith
    obtain ⟨l,m,hl,hm,ev⟩ := secant_identity (cx A) (cx B)
      (a := (a:ℂ)) (b := (b:ℂ)) (c := (c:ℂ)) (d := (d:ℂ)) (p := (p:ℂ)) (q := (q:ℂ))
      (by exact_mod_cast h) (by exact_mod_cast hc) (by exact_mod_cast hd) hr hs hn
    have hg : Generated (A+C p*B) (C t*B) 3 v := by
      have hy := (Generated.second (A+C p*B) (C t*B)).scale t⁻¹
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ht.ne',map_one,one_mul] at hy
      have hx := (Generated.first (A+C p*B) (C t*B)).add (hy.scale (-p))
      rw [map_neg,neg_mul,add_neg_cancel_right] at hx
      rw [e,bin3]
      exact ((((hx.pow 3).scale a).add (((hx.pow 2).mul hy).scale (3*b))).add
        ((hx.mul (hy.pow 2)).scale (3*c))).add ((hy.pow 3).scale d)
    refine Or.inr (Or.inr ⟨_,_,l,m,(w.shift p).scale_second ht.ne',hg,hl,hm,?_⟩)
    rw [e,cx_bin3,ev]
    simp only [cx,map_add,map_mul,map_sub,map_C,Complex.ofRealHom_eq_coe,r,s]
    ring
  · rw [← he] at hc hd
    exact Or.inl ⟨_,_,_,_,w.shift p,e.trans (tangent_identity A B hc hd)⟩
  · let t := Real.sqrt (p^2-q)
    have ht : 0 < t := Real.sqrt_pos_of_pos (sub_pos.mpr hgt)
    have ht' : t^2 = p^2-q := Real.sq_sqrt (sub_nonneg.mpr hgt.le)
    have hn : p+t ≠ p-t := by linarith
    obtain ⟨l,m,hl,hm,ev⟩ := secant_identity A B h hc hd
      (by linear_combination ht') (by linear_combination ht') hn
    exact Or.inr (Or.inl ⟨_,_,l,m,w.secant hn,hl,hm,e.trans ev⟩)

lemma classify_cubic {v A B : Poly} (w : Pencil v A B) (h : Generated A B 3 v) :
    CubicForms v := by
  obtain ⟨a,b',c',d,ev⟩ := h.cubic
  let b := b'/3
  let c := c'/3
  have e : v = bin3 A B a b c d := by
    rw [ev,bin3,show 3*b = b' by unfold b; ring,show 3*c = c' by unfold c; ring]
  by_cases h₁ : a*c-b^2 = 0
  · by_cases h₂ : d*b-c^2 = 0
    · by_cases hb : b = 0
      · have hc : c = 0 := by rw [hb,mul_zero] at h₂; nlinarith
        have ef : v = C a*A^3 + C d*B^3 := by simp [e,bin3,hb,hc]
        by_cases ha : a = 0
        · exact Or.inl ⟨B,A,d,0,w.flip,by simp [ef,ha]⟩
        by_cases hd : d = 0
        · exact Or.inl ⟨A,B,a,0,w,by simp [ef,hd]⟩
        exact Or.inr (Or.inl ⟨A,B,a,d,w,ha,hd,ef⟩)
      let t := c/b
      have ht : t*b = c := div_mul_cancel₀ _ hb
      have ha : a*t=b := by
        apply mul_right_cancel₀ hb
        rw [mul_assoc,ht]
        linear_combination h₁
      have hd : d=c*t := by
        apply mul_right_cancel₀ hb
        rw [mul_assoc,ht]
        linear_combination h₂
      have ec : c = 2*t*b-t^2*a := by linear_combination t*ha - ht
      have ed : d = 2*t*c-t^2*b := by linear_combination hd + t*ht
      exact Or.inl ⟨_,_,_,_,w.shift t,e.trans (tangent_identity A B ec ed)⟩
    apply classify_regular w.flip (a := d) (b := c) (c := b) (d := a) _ h₂
    rw [e,bin3,bin3]; ring
  exact classify_regular w e h₁

end Heat.Normal
