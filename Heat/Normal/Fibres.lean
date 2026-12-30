module

public import Heat.Normal.Descent
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! The fibres above distinct poles are coprime. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def Pole (r : RatFunc ℝ) : Option ℂ → Prop
  | none => r.denom.natDegree < height r
  | some t => Polynomial.aeval t r.denom = 0

def polarForm (A B : P ℂ) : Option ℂ → P ℂ
  | none => B
  | some t => A - C t * B

lemma polar_elim (U : P ℂ → Prop)
    (add : ∀ {a b}, U a → U b → U (a + b)) (scale : ∀ {a}, U a → ∀ c : ℂ, U (C c * a))
    {A B : P ℂ} {t u : Option ℂ} (hne : t ≠ u)
    (ht : U (polarForm A B t)) (hu : U (polarForm A B u)) : U A ∧ U B := by
  have fin {v : ℂ} (h : U (A - C v * B)) (hb : U B) : U A ∧ U B :=
    ⟨by simpa only [sub_add_cancel] using add h (scale hb v), hb⟩
  cases t with
  | none =>
    cases u with
    | none => contradiction
    | some s => exact fin hu ht
  | some s =>
    cases u with
    | none => exact fin ht hu
    | some r =>
      have h : s - r ≠ 0 := sub_ne_zero.mpr (fun e => hne (congrArg some e))
      have hc : U (C (s-r) * B) := by
        convert add hu (scale ht (-1)) using 1
        simp only [polarForm,map_neg,map_one,map_sub]
        ring
      apply fin ht
      simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul] using scale hc (s-r)⁻¹

lemma polar_coprime {A B : P ℂ} (h : IsRelPrime A B) {t u : Option ℂ} (hne : t ≠ u) :
    IsRelPrime (polarForm A B t) (polarForm A B u) := by
  intro f hf hg
  obtain ⟨ha,hb⟩ := polar_elim (f ∣ ·) (fun e e' => dvd_add e e')
    (fun e c => dvd_mul_of_dvd_right e _) hne hf hg
  exact h ha hb

lemma polar_ne {A B : Poly} (hb : B ≠ 0) (hi : ∀ c : ℝ, A ≠ C c * B)
    (t : Option ℂ) : polarForm (cx A) (cx B) t ≠ 0 := by
  cases t with
  | none => exact cx_ne hb
  | some r => exact sub_ne_zero.mpr (cx_independent hb hi r)

lemma polar_degree {A B : Poly} {n : ℕ} (ha : A.IsHomogeneous n) (hb : B.IsHomogeneous n)
    (t : Option ℂ) : (polarForm (cx A) (cx B) t).IsHomogeneous n := by
  cases t with
  | none => exact hb.map _
  | some r => exact (ha.map _).sub ((hb.map _).C_mul r)

lemma finite_pole {d : Polynomial ℝ} {m : ℕ} (hd : d.natDegree ≤ m)
    {s : ℂ} (hs : Polynomial.aeval s d = 0) (A B : Poly) :
    cx A - C s * cx B ∣ cx (binaryEval d m A B) := by
  have hz : C (Polynomial.aeval s d) * cx B^m = 0 := by rw [hs,map_zero,zero_mul]
  rw [← sub_zero (cx (binaryEval d m A B)),← hz,binaryEval,map_sum,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd),map_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : cx (C (d.coeff i)) = C (algebraMap ℝ ℂ (d.coeff i)) := map_C _ _
  rw [map_mul,hc,map_mul,map_pow,map_pow,Algebra.smul_def,map_mul,map_pow]
  convert dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow (cx A) (C s * cx B) i)
    (cx B^(m-i))) (C (algebraMap ℝ ℂ (d.coeff i))) using 1
  rw [mul_pow]
  conv_lhs => rhs; rhs; rw [show m = i + (m-i) from (Nat.add_sub_of_le h).symm, pow_add]
  ring

lemma infinite_pole {d : Polynomial ℝ} {m : ℕ} (hd : d.natDegree < m) (A B : Poly) :
    B ∣ binaryEval d m A B := by
  apply Finset.dvd_sum
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases h.eq_or_lt with rfl | h
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.sub_ne_zero_of_lt h)) _) _

lemma Pole.dvd {r : RatFunc ℝ} {t : Option ℂ} (h : Pole r t) (A B : Poly) :
    polarForm (cx A) (cx B) t ∣ cx (binaryEval r.denom (height r) A B) := by
  cases t with
  | none => exact map_dvd cx (infinite_pole h A B)
  | some s => exact finite_pole (le_max_right _ _) h A B

def PrimitivePair.support {v p q : Poly} (u : PrimitivePair v p q) (t : Option ℂ) :=
  Pole u.first t ∨ Pole u.second t

lemma PrimitivePair.support_dvd {v p q : Poly} (u : PrimitivePair v p q)
    {t : Option ℂ} (h : u.support t) :
    polarForm (cx u.A) (cx u.B) t ∣ (cx q)^3 := by
  rw [← map_pow]
  rcases h with e | e
  · exact (e.dvd _ _).trans (map_dvd cx ((u.first_eq.dvd u.coprime).trans
      (pow_dvd_pow _ (by decide))))
  exact (e.dvd _ _).trans (map_dvd cx (u.second_eq.dvd u.coprime))

end Heat.Normal
