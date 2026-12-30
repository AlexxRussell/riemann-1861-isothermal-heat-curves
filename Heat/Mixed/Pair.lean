module

public import Heat.Mixed.Distinct

@[expose] public section

/-! Reflection pairing of the eigenvalues when the Euler weight is unforced. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

variable {a b c s u A B E P Q R' : ℝ}

lemma Row.support (r : Row a b c s u 0 A P Q) (hu : u ≠ 0) (ha : a ≠ 0) :
    s = 2*a ∨ s = 4*a ∨ s = 2*a+2*b ∨ s = 2*a+2*c := by
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hA : A = 0 := by
    apply (mul_eq_zero.mp (r.pure.trans (zero_mul _))).resolve_left
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h₂)
  have hP : P = 0 := by
    apply (mul_eq_zero.mp (r.left.trans (by ring))).resolve_left
    exact mul_ne_zero two_ne_zero (by intro e; apply h₃; linarith)
  have hQ : Q = 0 := by
    apply (mul_eq_zero.mp (r.right.trans (by ring))).resolve_left
    exact mul_ne_zero two_ne_zero (by intro e; apply h₄; linarith)
  have e := r.trace
  rw [hA,hP,hQ,mul_zero,mul_zero,zero_add,zero_add,zero_sub] at e
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hu)
    (sub_ne_zero.mpr h₁))) ha e.symm

lemma Rows.pair (r : Rows a b c s u 0 A B E P Q R') (hu : u ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    s = 2*a+2*b ∨ s = 2*c+2*a ∨ s = 2*b+2*c := by
  by_contra! h
  have hx := r.x.support hu ha
  have hy := r.y.support hu hb
  have hz := r.z.support hu hc
  have h₁ := h.1
  have h₂ := h.2.1
  have h₃ := h.2.2
  rw [add_comm (2*a) (2*c)] at hx
  rw [add_comm (2*b) (2*a)] at hy
  rw [add_comm (2*c) (2*b)] at hz
  simp only [h₁,h₂,h₃,or_false] at hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  all_goals first | (apply hab; linarith) | (apply hbc; linarith) | (apply hac; linarith)

lemma Rows.paired (r : Rows a b c s u 0 A B E P Q R') (hu : u ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hs : s = 2*a+2*b) :
    (s = 4*c ∨ s = 2*c) ∧ A = 0 ∧ B = 0 ∧ Q = 0 ∧ R' = 0 ∧
    P = -12*u*a*b ∧ E = -u*(s-2*c)*c := by
  have hA : A = 0 := by
    apply (mul_eq_zero.mp (r.x.pure.trans (zero_mul _))).resolve_left
    exact mul_ne_zero (by norm_num) (by intro e; apply hab; linarith)
  have hB : B = 0 := by
    apply (mul_eq_zero.mp (r.y.pure.trans (zero_mul _))).resolve_left
    exact mul_ne_zero (by norm_num) (by intro e; apply hab; linarith)
  have hQ : Q = 0 := by
    apply (mul_eq_zero.mp (r.x.right.trans (by ring))).resolve_left
    exact mul_ne_zero two_ne_zero (by intro e; apply hbc; linarith)
  have hR : R' = 0 := by
    apply (mul_eq_zero.mp (r.y.left.trans (by ring))).resolve_left
    exact mul_ne_zero two_ne_zero (by intro e; apply hac; linarith)
  refine ⟨?_,hA,hB,hQ,hR,?_,?_⟩
  · rcases r.z.support hu hc with e | e | e | e
    · exact Or.inr e
    · exact Or.inl e
    · exfalso; apply hbc; linarith
    · exfalso; apply hac; linarith
  · have e := r.x.trace
    rw [hA,hQ,hs] at e
    linear_combination e/2
  · have e := r.z.trace
    rw [hQ,hR] at e
    linear_combination e/12

lemma pair_parameters (hc : c ≠ 0) (hs : s = 2*a+2*b) (he : s = 4*c ∨ s = 2*c) :
    ∃ (k t j : ℝ), (j = 1 ∨ j = 2) ∧ a = k*(1+t) ∧ b = k*(1-t) ∧
      c = k*j ∧ s = 4*k := by
  have h₀ : a+b ≠ 0 := by
    intro e; apply hc; rcases he with h | h <;> linarith
  have h₁ : a = ((a+b)/2)*(1+(a-b)/(a+b)) := by field_simp; ring
  have h₂ : b = ((a+b)/2)*(1-(a-b)/(a+b)) := by field_simp; ring
  rcases he with h | h
  · exact ⟨(a+b)/2,(a-b)/(a+b),1,Or.inl rfl,h₁,h₂,by linarith,by linarith⟩
  exact ⟨(a+b)/2,(a-b)/(a+b),2,Or.inr rfl,h₁,h₂,by linarith,by linarith⟩

lemma pair_form (k t j u : ℝ) (hj : j = 1 ∨ j = 2) :
    let a := k*(1+t)
    let b := k*(1-t)
    let c := k*j
    factor (D a b c)
      (even4 0 0 (-u*(4*k-2*c)*c) (-12*u*a*b) 0 0) u = C (-u*k^3)*sixth t j := by
  dsimp only
  have hD : D (k*(1+t)) (k*(1-t)) (k*j) = C k*q6 t j := by
    simp only [D,q6,map_mul]; ring
  have hE : even4 0 0 (-u*(4*k-2*(k*j))*(k*j)) (-12*u*(k*(1+t))*(k*(1-t))) 0 0 =
      C (-u*k^2) * tail6 t (if j = 1 then 2 else 0) := by
    rcases hj with rfl | rfl <;>
      norm_num [even4,tail6,map_mul,map_add,map_sub,map_pow,map_ofNat] <;> ring
  rw [hD,hE,sixth,factor]
  simp only [map_mul,map_neg,map_pow]
  ring

lemma Rows.six_pair (r : Rows a b c s u 0 A B E P Q R') (hu : u ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hs : s = 2*a+2*b) :
    SixFamilies (factor (D a b c) (even4 A B E P Q R') u) := by
  obtain ⟨h,rfl,rfl,rfl,rfl,rfl,rfl⟩ := r.paired hu hc hab hbc hac hs
  obtain ⟨k,t,j,hj,rfl,rfl,rfl,rfl⟩ := pair_parameters hc hs h
  rw [pair_form k t j u hj]
  exact (Sixth.direct ⟨t,j,hj,rfl⟩).scale _

lemma Rows.cycle (r : Rows a b c s u 0 A B E P Q R') : Rows c a b s u 0 E A B Q R' P :=
  ⟨r.z,r.x,r.y⟩

lemma cycle_iff (a b c A B E P Q R' u : ℝ) :
    SixFamilies (factor (D a b c) (even4 A B E P Q R') u) ↔
    SixFamilies (factor (D c a b) (even4 E A B Q R' P) u) := by
  have he : rotate cyc (even4 A B E P Q R') = even4 E A B Q R' P := by
    simp [even4,rotate,x,y,z,lin,cyc,Fin.sum_univ_three]
    ring
  rw [← six_rotate_iff _ cyc_orth,factor,factor]
  simp only [map_mul,map_sub,map_pow,rotate_C,rotate_cyc,he]

theorem Rows.sixth (r : Rows a b c s u 0 A B E P Q R') (hu : u ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    SixFamilies (factor (D a b c) (even4 A B E P Q R') u) := by
  rcases r.pair hu ha hb hc hab hbc hac with e | e | e
  · exact r.six_pair hu hc hab hbc hac e
  · rw [cycle_iff]
    exact r.cycle.six_pair hu hb hac.symm hab hbc.symm e
  · rw [cycle_iff,cycle_iff]
    exact r.cycle.cycle.six_pair hu ha hbc hac.symm hab.symm e

end Heat.Normal
