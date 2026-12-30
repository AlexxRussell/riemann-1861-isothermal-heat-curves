module

public import Heat.Fibre
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The polynomial rank test in coordinates

Everything up to the real specialization is valid over a commutative ring.
The Euclidean product here is bilinear, including after extension to ℂ.
-/

noncomputable section

namespace Heat.Normal
open MvPolynomial

abbrev Ix := Fin 3
abbrev P (K : Type) [CommRing K] := MvPolynomial Ix K

variable {K : Type} [CommRing K]

def L (p : P K) : P K :=
  pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

def G (p q : P K) : P K :=
  pderiv 0 p * pderiv 0 q + pderiv 1 p * pderiv 1 q + pderiv 2 p * pderiv 2 q

def J (p q r : P K) : P K :=
  pderiv 0 p * (pderiv 1 q * pderiv 2 r - pderiv 2 q * pderiv 1 r) +
  pderiv 1 p * (pderiv 2 q * pderiv 0 r - pderiv 0 q * pderiv 2 r) +
  pderiv 2 p * (pderiv 0 q * pderiv 1 r - pderiv 1 q * pderiv 0 r)

def Admissible (p : P K) : Prop := J p (L p) (L (L p)) = 0

theorem admissible_iff (v : Poly) : Admissible v ↔ stays v := (stays_iff v).symm

theorem admissible_ordinary (v : Poly) :
    Admissible v ↔ ∀ a : Point,
      ¬LinearIndependent ℝ ![gradient (realize v) a,
        gradient (laplacian (realize v)) a,
        gradient (laplacian (laplacian (realize v))) a] := by
  simp only [laplacian_realize, gradient_realize]
  exact admissible_iff v

theorem L_add (p q : P K) : L (p+q) = L p + L q := by
  simp only [L, map_add]
  abel

theorem L_sub (p q : P K) : L (p-q) = L p - L q := by
  simp only [L, map_sub]
  abel

theorem L_scale (c : K) (p : P K) : L (C c * p) = C c * L p := by
  simp only [L, pderiv_C_mul, mul_add]

theorem L_mul (p q : P K) : L (p*q) = L p * q + 2 * G p q + p * L q := by
  simp only [L, G, pderiv_mul, map_add]
  ring

theorem G_comm (p q : P K) : G p q = G q p := by
  simp only [G]
  ring

theorem G_add (p q r : P K) : G (p+q) r = G p r + G q r := by
  simp only [G, map_add]
  ring

theorem G_scale (c : K) (p q : P K) : G (C c * p) q = C c * G p q := by
  simp only [G, pderiv_C_mul]
  ring

theorem G_mul (p q r : P K) : G (p*q) r = G p r * q + p * G q r := by
  simp only [G, pderiv_mul]
  ring

theorem G_sq (p q : P K) : G (p^2) q = 2 * p * G p q := by
  rw [pow_two, G_mul]
  ring

theorem L_sq (p : P K) : L (p^2) = 2 * p * L p + 2 * G p p := by
  rw [pow_two, L_mul]
  ring

theorem L_cube (p : P K) : L (p^3) = 3 * p^2 * L p + 6 * p * G p p := by
  rw [pow_succ, L_mul, G_sq, L_sq]
  ring

theorem L_zero : L (0 : P K) = 0 := by simp [L]

theorem Admissible.scale {v : P K} (h : Admissible v) (c : K) :
    Admissible (C c * v) := by
  unfold Admissible at *
  rw [L_scale, L_scale]
  calc
    _ = C c ^ 3 * J v (L v) (L (L v)) := by
      simp only [J, pderiv_C_mul]
      ring
    _ = 0 := by rw [h, mul_zero]

/-- The gradient is a polynomial combination of two specified gradients. -/
def Two (x y f : P K) : Prop :=
  ∃ a b : P K, ∀ i, pderiv i f = a * pderiv i x + b * pderiv i y

namespace Two
variable {x y f g : P K}

theorem left (x y : P K) : Two x y x := ⟨1, 0, by simp⟩

theorem right (x y : P K) : Two x y y := ⟨0, 1, by simp⟩

theorem const (x y : P K) (a : K) : Two x y (C a) := ⟨0, 0, by simp⟩

theorem zero (x y : P K) : Two x y 0 := ⟨0, 0, by simp⟩

theorem add (hf : Two x y f) (hg : Two x y g) : Two x y (f+g) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a+c, b+d, fun i => ?_⟩
  rw [map_add, ha, hc]
  ring

theorem sub (hf : Two x y f) (hg : Two x y g) : Two x y (f-g) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a-c, b-d, fun i => ?_⟩
  rw [map_sub, ha, hc]
  ring

theorem mul (hf : Two x y f) (hg : Two x y g) : Two x y (f*g) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a*g+f*c, b*g+f*d, fun i => ?_⟩
  rw [pderiv_mul, ha, hc]
  ring

theorem scale (hf : Two x y f) (a : K) : Two x y (C a * f) :=
  (const x y a).mul hf

theorem pow (hf : Two x y f) (n : ℕ) : Two x y (f^n) := by
  induction n with
  | zero => simpa using const x y (1 : K)
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem jacobian {p q r : P K} (hp : Two x y p) (hq : Two x y q) (hr : Two x y r) :
    J p q r = 0 := by
  obtain ⟨a,b,hp⟩ := hp
  obtain ⟨c,d,hq⟩ := hq
  obtain ⟨e,f,hr⟩ := hr
  simp only [J, hp, hq, hr]
  ring

theorem stays (hf : Two x y f) (hp : Two x y (L f)) (hq : Two x y (L (L f))) :
    Admissible f := hf.jacobian hp hq

end Two

/-- The fifth rule does not need to exclude any exceptional locus of Q. -/
theorem ruleFive {v Q : P K} (a b c : K)
    (hv : v = C a * (Q * L v) + C b * Q^3) (hq : L (L v) = C c * Q) :
    Admissible v := by
  have hx := Two.left Q (L v)
  have hy := Two.right Q (L v)
  have h : Two Q (L v) v := by
    exact Eq.mp (congrArg (Two Q (L v)) hv.symm)
      (((hx.mul hy).scale a).add ((hx.pow 3).scale b))
  exact h.stays hy (by rw [hq]; exact hx.scale c)

theorem biharmonic {v : P K} (h : L (L v) = 0) : Admissible v := by
  simp [Admissible, h, J]

theorem L_map {R : Type} [CommRing R] (φ : K →+* R) (f : P K) :
    L (MvPolynomial.map φ f) = MvPolynomial.map φ (L f) := by
  simp only [L, pderiv_map, map_add]

theorem J_map {R : Type} [CommRing R] (φ : K →+* R) (p q r : P K) :
    J (MvPolynomial.map φ p) (MvPolynomial.map φ q) (MvPolynomial.map φ r) =
      MvPolynomial.map φ (J p q r) := by
  simp only [J, pderiv_map, map_add, map_mul, map_sub]

theorem admissible_map_iff {R : Type} [CommRing R] (φ : K →+* R)
    (hinj : Function.Injective φ) (f : P K) :
    Admissible (MvPolynomial.map φ f) ↔ Admissible f := by
  unfold Admissible
  rw [L_map, L_map, J_map, ← map_zero (MvPolynomial.map φ),
    (MvPolynomial.map_injective φ hinj).eq_iff]

end Heat.Normal
