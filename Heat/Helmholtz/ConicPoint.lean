module

public import Heat.Helmholtz.ConicProjective

@[expose] public section

/-! Evaluation of a homogeneous row at finite points and at infinity on the complex null conic. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


abbrev Direction := Fin 3 → ℂ

variable {n m k : ℕ} {P Q : RingC} {A B D : Row}

def spot : Option ℂ → ℕ → RingC →ₗ[ℂ] ℂ
  | none, n => Polynomial.lcoeff ℂ n
  | some z, _ => (Polynomial.aeval z).toLinearMap

lemma finite_spot (z : ℂ) (n : ℕ) (P : RingC) : spot (some z) n P = P.eval z := by
  simp [spot]

lemma top_spot (n : ℕ) (P : RingC) : spot none n P = P.coeff n := rfl

lemma spot_C (s : Option ℂ) (c : ℂ) : spot s 0 (C c) = c := by
  cases s
  · rw [top_spot,coeff_C_zero]
  rw [finite_spot,eval_C]

lemma spot_mul (s : Option ℂ) (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ m) :
    spot s (n+m) (P*Q) = spot s n P * spot s m Q := by
  cases s
  · exact coeff_mul_add_eq_of_natDegree_le hp hq
  simp only [finite_spot,eval_mul]

def volumeC (X Y Z : Direction) := X ⬝ᵥ (Y ⨯₃ Z)

lemma volumeC_formula (X Y Z : Direction) :
    volumeC X Y Z = X 0*(Y 1*Z 2-Y 2*Z 1) + X 1*(Y 2*Z 0-Y 0*Z 2) +
      X 2*(Y 0*Z 1-Y 1*Z 0) := by
  simp [volumeC,dotProduct,cross_apply,Fin.sum_univ_three]

lemma spot_entry (s : Option ℂ) (ha : Bounded n A) (hb : Bounded m B) (hc : Bounded k D)
    (i j l : Fin 3) :
    spot s (n+(m+k)) (A i * (B j*D l - B l*D j)) =
      spot s n (A i) * (spot s m (B j)*spot s k (D l)-spot s m (B l)*spot s k (D j)) := by
  rw [spot_mul s (ha i) ((natDegree_sub_le _ _).trans
    (max_le (deg_mul (hb j) (hc l)) (deg_mul (hb l) (hc j)))),map_sub,
    spot_mul s (hb j) (hc l),spot_mul s (hb l) (hc j)]

lemma spot_minor (s : Option ℂ) (ha : Bounded n A) (hb : Bounded m B) (hc : Bounded k D) :
    spot s (n+(m+k)) (minor A B D) =
    volumeC (spot s n ∘ A) (spot s m ∘ B) (spot s k ∘ D) := by
  rw [minor_formula,volumeC_formula,map_add,map_add,spot_entry s ha hb hc,
    spot_entry s ha hb hc,spot_entry s ha hb hc]
  rfl

def direction (s : Option ℂ) : Direction := spot s 2 ∘ coord

lemma direction_some (z : ℂ) :
    direction (some z) = ![(1-z^2)/2,Complex.I*(1+z^2)/2,z] := by
  funext i
  fin_cases i <;> simp [direction,coord,finite_spot] <;> ring

lemma direction_none : direction none = ![-1/2,Complex.I/2,0] := by
  funext i
  fin_cases i
  · change (C (1/2 : ℂ) * (1-X^2)).coeff 2 = -1/2
    rw [coeff_C_mul,coeff_sub,coeff_one,coeff_X_pow]
    norm_num
  · change (C (Complex.I/2) * (1+X^2)).coeff 2 = Complex.I/2
    rw [coeff_C_mul,coeff_add,coeff_one,coeff_X_pow]
    norm_num
  · change (X : RingC).coeff 2 = 0
    rw [coeff_X]
    norm_num

end Heat.Helmholtz.Conic
