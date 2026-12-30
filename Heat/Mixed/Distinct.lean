module

public import Heat.Mixed.Rows

@[expose] public section

/-! For three distinct eigenvalues only even monomials can remain. A zero
eigenvalue then forces the form to be binary. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

variable {a b c s u d A B E P Q R' : ℝ} {h : Poly}

lemma one_weight {x y z a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : (s-a)*x = 0) (hb : (s-b)*y = 0) (hc : (s-c)*z = 0) (he : x+y+z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases mul_eq_zero.mp ha with ea | rfl
  · have hy := (mul_eq_zero.mp hb).resolve_left (by rw [sub_eq_zero.mp ea]; exact sub_ne_zero.mpr hab)
    have hz := (mul_eq_zero.mp hc).resolve_left (by rw [sub_eq_zero.mp ea]; exact sub_ne_zero.mpr hac)
    exact ⟨by simpa [hy,hz] using he,hy,hz⟩
  rcases mul_eq_zero.mp hb with eb | rfl
  · have hz := (mul_eq_zero.mp hc).resolve_left (by rw [sub_eq_zero.mp eb]; exact sub_ne_zero.mpr hbc)
    exact ⟨rfl,by simpa [hz] using he,hz⟩
  exact ⟨rfl,rfl,by simpa using he⟩

lemma OddRow.distinct (r : OddRow a b c s A B E)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : A = 0 ∧ B = 0 ∧ E = 0 := by
  have e := one_weight (s := s) (a := 3*a+b) (b := a+3*b) (c := a+b+2*c)
    (x := 3*A) (y := 3*B) (z := E)
    (by intro h; apply hab; linarith) (by intro h; apply hbc; linarith)
    (by intro h; apply hac; linarith) (by linear_combination 3*r.left)
    (by linear_combination 3*r.right) (by linear_combination r.mixed) r.trace
  simpa using e

lemma Weights.distinct (w : Weights a b c s u d h)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : h = evenPart h := by
  have e₁ := w.xy.distinct hab hbc hac
  have e₂ := w.xz.distinct hac hbc.symm hab
  have e₃ := w.yz.distinct hbc hac.symm hab.symm
  refine (expand_four h w.hom).trans ?_
  simp [oddPart,D,e₁.1,e₁.2.1,e₁.2.2,e₂.1,e₂.2.1,e₂.2.2,e₃.1,e₃.2.1,e₃.2.2]

lemma Row.zero (r : Row 0 a b s u d A P Q) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    A = 0 ∧ P = 0 ∧ Q = 0 := by
  have e := one_weight (s := s) (a := 0) (b := 2*a) (c := 2*b)
    (x := 12*A) (y := 2*P) (z := 2*Q)
    (by intro h; apply ha; linarith) (by intro h; apply hab; linarith)
    (by intro h; apply hb; linarith) (by linear_combination 3*r.pure)
    (by linear_combination r.left) (by linear_combination r.right)
    (by linear_combination r.trace)
  simpa using e

lemma degree_factor {q h : Poly} (hq : q.IsHomogeneous 2) (hh : h.IsHomogeneous 4)
    (u : ℝ) : (factor q h u).IsHomogeneous 6 :=
  hq.mul (hh.sub ((hq.pow 2).C_mul u))

lemma fixed_factor {q h : Poly} (hq : q.IsHomogeneous 2) (hh : h.IsHomogeneous 4)
    (hq' : Fixed (axis 2) q) (hh' : Fixed (axis 2) h) (u : ℝ) :
    SixFamilies (factor q h u) := by
  apply fixed_z (degree_factor hq hh u)
  unfold factor
  rw [sub_eq_add_neg,← neg_mul,← map_neg]
  exact hq'.mul (hh'.add ((hq'.pow _).scale _))

lemma Weights.zero_last (w : Weights a b 0 s u d h)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : SixFamilies (factor (D a b 0) h u) := by
  apply fixed_factor (degree_D ..) w.hom (D_fixed ..)
  have e := w.rows.z.zero ha hb hab
  rw [w.distinct hab hb ha,evenPart,even4,e.1,e.2.1,e.2.2]
  simp [Fixed,directional,axis,Pi.single_apply,x,y]

end Heat.Normal
