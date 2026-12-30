module

public import Heat.Mixed.AxialRows

@[expose] public section

/-! Explicit projection to the radial part and the two planar harmonics.
No Haar-averaging lemma is required. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def harmonic4 (a b : ℝ) : Poly :=
  C a * (x^4 + y^4 - 6*(x^2*y^2)) + C b * (x^3*y - x*y^3)

def harmonic3 (a b : ℝ) : Poly :=
  C a * (x^3 - 3*x*y^2) + C b * (y^3 - 3*x^2*y)

lemma degree_x : x.IsHomogeneous 1 := isHomogeneous_X ℝ _
lemma degree_y : y.IsHomogeneous 1 := isHomogeneous_X ℝ _

lemma planar4 (a b : ℝ) : Planar 4 (harmonic4 a b) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hx := degree_x
    have hy := degree_y
    exact ((((hx.pow 4).add (hy.pow 4)).sub (degree_num ((hx.pow 2).mul (hy.pow 2)) 6)).C_mul a).add
      ((((hx.pow 3).mul hy).sub (hx.mul (hy.pow 3))).C_mul b)
  · norm_num [L,harmonic4,x,y,pderiv_pow,pderiv_mul,pderiv_numeral]
    ring
  · simp [harmonic4,x,y,pderiv_numeral]

lemma planar3 (a b : ℝ) : Planar 3 (harmonic3 a b) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hx := degree_x
    have hy := degree_y
    exact (((hx.pow 3).sub ((degree_num hx 3).mul (hy.pow 2))).C_mul a).add
      (((hy.pow 3).sub ((degree_num (hx.pow 2) 3).mul hy)).C_mul b)
  · norm_num [L,harmonic3,x,y,pderiv_pow,pderiv_mul,pderiv_numeral]
    ring
  · simp [harmonic3,x,y,pderiv_numeral]

def radial4 (X Y Z : ℝ) : Poly := C X*ρ^2 + C Y*(ρ*z^2) + C Z*z^4

lemma block_identity (A Z P Q w l m : ℝ) :
    even4 A A Z P Q Q + (x*y*D w (-w) 0 +
      x*z*D l (-3*l) 0 + y*z*D (-3*m) m 0) =
      radial4 ((6*A+P)/8) Q Z + harmonic4 ((2*A-P)/8) w + z*harmonic3 l m := by
  let r : ℝ := (6*A+P)/8
  let t : ℝ := (2*A-P)/8
  have e : C A = (C r + C t : Poly) := by rw [← map_add]; congr 1; unfold r t; ring
  have f : C P = (2*C r - 6*C t : Poly) := by
    rw [← map_ofNat (C : ℝ →+* Poly) 2,← map_ofNat (C : ℝ →+* Poly) 6,← map_mul,← map_mul,
      ← map_sub]
    congr 1
    unfold r t
    ring
  change even4 A A Z P Q Q + _ = radial4 r Q Z + harmonic4 t w + z*harmonic3 l m
  simp only [radial4,even4,harmonic4,harmonic3,ρ,D,map_neg,map_mul,map_zero,map_ofNat,e,f]
  ring

theorem Weights.blocks {a c s u d : ℝ} {h : Poly} (w : Weights a a c s u d h) (hc : a ≠ c) :
    ∃ (X Y Z : ℝ) (H K : Poly), AxialRows a c s u d X Y Z ∧ Planar 4 H ∧ Planar 3 K ∧
      (s ≠ 4*a → H = 0) ∧ (s ≠ 3*a+c → K = 0) ∧ h = radial4 X Y Z + H + z*K := by
  obtain ⟨hb,hr,hw,hax⟩ := w.rows.equal hc w.rel
  obtain ⟨hy,hz,h₁⟩ := w.xy.equal hc
  obtain ⟨hxz,hxyy,h₂⟩ := w.xz.unequal hc
  obtain ⟨hyz,hxxy,h₃⟩ := w.yz.unequal hc
  refine ⟨_,_,_,_,_,hax,planar4 ((2*coeff3 h 4 0 0 - coeff3 h 2 2 0)/8)
    (coeff3 h 3 1 0),planar3 (coeff3 h 3 0 1) (coeff3 h 0 3 1),?_,?_,?_⟩
  · intro he
    simp [harmonic4,hw he,h₁ he]
  · intro he
    simp [harmonic3,h₂ he,h₃ he]
  refine (expand_four h w.hom).trans ?_
  rw [evenPart,oddPart,hb,hr,hy,hz,hxz,hxyy,hyz,hxxy]
  exact block_identity _ _ _ _ _ _ _

end Heat.Normal
