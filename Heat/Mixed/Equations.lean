module

public import Heat.Mixed.Diagonal

@[expose] public section

/-! Reduction of the mixed-product rule to a weighted Euler equation and a
prescribed trace for a homogeneous quartic. We write u = β / (2α). -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma SixFamilies.scale {v : Poly} (h : SixFamilies v) (a : ℝ) : SixFamilies (C a*v) := by
  obtain ⟨A,c,w,ha,hw,rfl⟩ := h
  exact ⟨A,a*c,w,ha,hw,by rw [map_mul,mul_assoc]⟩

lemma Second.direct {v : Poly} (h : Second v) : SixFamilies v :=
  Listed.direct (Or.inr (Or.inl h))

lemma Third.direct {v : Poly} (h : Third v) : SixFamilies v :=
  Listed.direct (Or.inr (Or.inr (Or.inl h)))

lemma Fourth.direct {v : Poly} (h : Fourth v) : SixFamilies v :=
  Listed.direct (Or.inr (Or.inr (Or.inr (Or.inl h))))

lemma Fifth.direct {v : Poly} (h : Fifth v) : SixFamilies v :=
  Listed.direct (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

lemma Sixth.direct {v : Poly} (h : Sixth v) : SixFamilies v :=
  Listed.direct (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

lemma degree_D (a b c : ℝ) : (D a b c).IsHomogeneous 2 :=
  (((isHomogeneous_X_pow (0 : Ix) 2).C_mul a).add
    ((isHomogeneous_X_pow (1 : Ix) 2).C_mul b)).add ((degree_z.pow 2).C_mul c)

lemma pderiv_numeral (i : Ix) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : Poly) = 0 := (pderiv i).map_natCast n

lemma L_D (a b c : ℝ) : L (D a b c) = C (2*(a+b+c)) := by
  norm_num [D,x,y,z,L,pderiv_pow,pderiv_mul,pderiv_numeral,map_ofNat]
  ring

lemma G_D (a b c : ℝ) :
    G (D a b c) (D a b c) = 4*D (a^2) (b^2) (c^2) := by
  norm_num [D,x,y,z,G,pderiv_pow,pderiv_mul]
  ring

lemma R5.rotate_by {v p q : Poly} (h : R5 v p q) (A : Mat ℝ) :
    R5 (rotate A v) (rotate A p) (rotate A q) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,by rw [h]; simp only [map_add,map_mul,map_pow,rotate_C]⟩

def factor (q h : Poly) (u : ℝ) : Poly := q * (h - C u*q^2)

structure Weights (a b c s u d : ℝ) (h : Poly) : Prop where
  hom : h.IsHomogeneous 4
  weight : 4*C s*h - 2*G (D a b c) h = C d*D a b c^2
  lap : L h = C (1+12*u*(a+b+c))*D a b c + C (24*u)*D (a^2) (b^2) (c^2)
  rel : d = 1+12*u*(a+b+c+s)

lemma weighted_shift {v p q : Poly} {α β s u T : ℝ} (ha : α ≠ 0)
    (hs : 4*s + 2*T = α⁻¹) (hu : β = 2*α*u)
    (hp : L v = p) (hq : L p = q) (ht : L q = C (2*T))
    (hv : v = C α * (q*p) + C β * q^3) :
    let h := p + C (3*u)*q^2
    v = C α * factor q h u ∧
    L h = C (1+12*u*T)*q + C (6*u)*G q q ∧
    4*C s*h - 2*G q h = C (1+12*u*(T+s))*q^2 := by
  dsimp only
  have e : C α⁻¹ * (C α : Poly) = 1 := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  have e' : 4*C s + 2*C T = (C α⁻¹ : Poly) := by rw [← hs,map_add,map_mul,map_mul,map_ofNat,map_ofNat]
  rw [hv,hu,L_add,L_scale,L_sq,hq,ht,G_comm q (p + _),G_add,G_scale,G_sq,G_comm p]
  rw [hv,hu,L_add,L_scale,L_scale,L_mul,L_cube,ht,hq] at hp
  simp only [factor,map_mul,map_ofNat,map_add,map_one] at hp ⊢
  refine ⟨by ring,by ring,?_⟩
  linear_combination -C α⁻¹*hp + (2*C T*p + 2*G q p + (1+12*C u*C T)*q^2 +
    12*C u*q*G q q)*e + p*e'

theorem mixed_shift {a b c α β : ℝ} {v : Poly} (hv : v.IsHomogeneous 6)
    (hq : L (L v) = D a b c) (ha : α ≠ 0)
    (e : v = C α * (D a b c * L v) + C β * D a b c^3) :
    ∃ (s u d : ℝ) (h : Poly), Weights a b c s u d h ∧ v = C α * factor (D a b c) h u := by
  let s := (α⁻¹ - 2*(a+b+c))/4
  let u := β/(2*α)
  have hs : 4*s + 2*(a+b+c) = α⁻¹ := by unfold s; ring
  have hu : β = 2*α*u := by unfold u; field_simp
  obtain ⟨ev,el,ew⟩ := weighted_shift ha hs hu rfl hq (L_D a b c) e
  rw [G_D] at el
  have hp : (L v).IsHomogeneous 4 := lap_homogeneous hv
  refine ⟨s,u,1+12*u*(a+b+c+s),_,⟨hp.add (((degree_D a b c).pow 2).C_mul (3*u)),ew,?_,rfl⟩,ev⟩
  rw [el,map_mul C 6,map_mul C 24,map_ofNat,map_ofNat]
  ring

end Heat.Normal
