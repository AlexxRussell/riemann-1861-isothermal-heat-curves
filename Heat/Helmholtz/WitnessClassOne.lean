module

public import Heat.Helmholtz.WitnessAlong
public import Heat.Helmholtz.WitnessSection

@[expose] public section

/-! Explicit Class 1 (rank-four) witness on the exact ball B_{10^{-6}}(1/2, 1/3, 1/4)
from `subsec:triples-wit`:
  a = e^x + e^y + e^z, b = e^{2x} + e^{2y} + e^{√5 x} cos y, c = 1,
with eigenvalues (1, 4, 0). Fixed-point integer interval arithmetic (scale D = 10^4)
certifies V_1 > 15 > 0 and det(VG, V²G, V³G) < -3.6×10^{11} < -1 everywhere on the ball,
hence arcRank = globalRank = 4 everywhere on B_{10^{-6}}(1/2, 1/3, 1/4). -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace ClassOne

def p0 : Point := ![1 / 2, 1 / 3, 1 / 4]
def rad : ℝ := 1 / 10 ^ 6
def dom : Set Point := ball p0 rad

def a (p : Point) : ℝ := exp (p 0) + exp (p 1) + exp (p 2)
def b (p : Point) : ℝ := exp (2 * p 0) + exp (2 * p 1) + exp (√5 * p 0) * cos (p 1)
def c (_ : Point) : ℝ := 1

private abbrev D : ℤ := 10000
private abbrev Iv := ℤ × ℤ

private def In (x : ℝ) (iv : Iv) : Prop :=
  (iv.1 : ℝ) ≤ (D : ℝ) * x ∧ (D : ℝ) * x ≤ (iv.2 : ℝ)

private def fdiv (m : ℤ) : ℤ := m.ediv D
private def cdiv (m : ℤ) : ℤ := -((-m).ediv D)

private def iadd (u v : Iv) : Iv := (u.1 + v.1, u.2 + v.2)
private def isub (u v : Iv) : Iv := (u.1 - v.2, u.2 - v.1)
private def ineg (u : Iv) : Iv := (-u.2, -u.1)
private def iscl (k : ℤ) (u : Iv) : Iv := if 0 ≤ k then (k * u.1, k * u.2) else (k * u.2, k * u.1)
private def imul (u v : Iv) : Iv :=
  let p1 := u.1 * v.1
  let p2 := u.1 * v.2
  let p3 := u.2 * v.1
  let p4 := u.2 * v.2
  (fdiv (min (min p1 p2) (min p3 p4)), cdiv (max (max p1 p2) (max p3 p4)))

private lemma fdiv_le (m : ℤ) : (fdiv m : ℝ) * (D : ℝ) ≤ (m : ℝ) := by
  have h : fdiv m * D ≤ m := by
    unfold fdiv
    have := Int.ediv_mul_le m (by decide : D ≠ 0)
    omega
  exact_mod_cast h

private lemma le_cdiv (m : ℤ) : (m : ℝ) ≤ (cdiv m : ℝ) * (D : ℝ) := by
  have h : m ≤ cdiv m * D := by
    unfold cdiv
    have h0 : (-m) / D * D ≤ -m := Int.ediv_mul_le (-m) (by decide : D ≠ 0)
    have h1 := Int.neg_le_neg h0
    rw [neg_neg, ← neg_mul] at h1
    exact h1
  exact_mod_cast h

private lemma In.add {x y : ℝ} {u v : Iv} (hx : In x u) (hy : In y v) : In (x + y) (iadd u v) := by
  unfold In at hx hy ⊢; dsimp only [iadd]; push_cast [D] at hx hy ⊢
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

private lemma In.sub {x y : ℝ} {u v : Iv} (hx : In x u) (hy : In y v) : In (x - y) (isub u v) := by
  unfold In at hx hy ⊢; dsimp only [isub]; push_cast [D] at hx hy ⊢
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma In.neg {x : ℝ} {u : Iv} (hx : In x u) : In (-x) (ineg u) := by
  unfold In at hx ⊢; dsimp only [ineg]; push_cast [D] at hx ⊢
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma In.scl (k : ℤ) {x : ℝ} {u : Iv} (hx : In x u) : In ((k : ℝ) * x) (iscl k u) := by
  unfold In at hx ⊢; unfold iscl
  split_ifs with hk
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only; push_cast [D] at hx ⊢
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    dsimp only; push_cast [D] at hx ⊢
    exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

private lemma In.mul {x y : ℝ} {u v : Iv} (hx : In x u) (hy : In y v) : In (x * y) (imul u v) := by
  unfold In at hx hy ⊢
  have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have bilin_lo (a b a1 a2 b1 b2 : ℝ) (ha1 : a1 ≤ a) (ha2 : a ≤ a2)
      (hb1 : b1 ≤ b) (hb2 : b ≤ b2) :
      min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ a * b := by
    have hstep (c : ℝ) : min (c * b1) (c * b2) ≤ c * b := by
      by_cases hc : 0 ≤ c
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    have h1 : min (a1 * b) (a2 * b) ≤ a * b := by
      by_cases hb : 0 ≤ b
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    exact (min_le_min (hstep a1) (hstep a2)).trans h1
  have bilin_hi (a b a1 a2 b1 b2 : ℝ) (ha1 : a1 ≤ a) (ha2 : a ≤ a2)
      (hb1 : b1 ≤ b) (hb2 : b ≤ b2) :
      a * b ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
    have hstep (c : ℝ) : c * b ≤ max (c * b1) (c * b2) := by
      by_cases hc : 0 ≤ c
      · exact (by nlinarith : c * b ≤ c * b2).trans (le_max_right _ _)
      · exact (by nlinarith : c * b ≤ c * b1).trans (le_max_left _ _)
    have h1 : a * b ≤ max (a1 * b) (a2 * b) := by
      by_cases hb : 0 ≤ b
      · exact (by nlinarith : a * b ≤ a2 * b).trans (le_max_right _ _)
      · exact (by nlinarith : a * b ≤ a1 * b).trans (le_max_left _ _)
    exact h1.trans (max_le_max (hstep a1) (hstep a2))
  let loM := min (min (u.1 * v.1) (u.1 * v.2)) (min (u.2 * v.1) (u.2 * v.2))
  let hiM := max (max (u.1 * v.1) (u.1 * v.2)) (max (u.2 * v.1) (u.2 * v.2))
  have hprod_lo : (loM : ℝ) ≤ ((D : ℝ) * x) * ((D : ℝ) * y) := by
    have hcast : (loM : ℝ) = min (min ((u.1 : ℝ) * v.1) (u.1 * v.2))
        (min ((u.2 : ℝ) * v.1) (u.2 * v.2)) := by
      simp only [loM, Int.cast_min, Int.cast_mul, min_assoc]
    rw [hcast]; exact bilin_lo _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2
  have hprod_hi : ((D : ℝ) * x) * ((D : ℝ) * y) ≤ (hiM : ℝ) := by
    have hcast : (hiM : ℝ) = max (max ((u.1 : ℝ) * v.1) (u.1 * v.2))
        (max ((u.2 : ℝ) * v.1) (u.2 * v.2)) := by
      simp only [hiM, Int.cast_max, Int.cast_mul, max_assoc]
    rw [hcast]; exact bilin_hi _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2
  change (fdiv loM : ℝ) ≤ (D : ℝ) * (x * y) ∧ (D : ℝ) * (x * y) ≤ (cdiv hiM : ℝ)
  exact ⟨by have := (fdiv_le loM).trans hprod_lo; nlinarith,
         by have := hprod_hi.trans (le_cdiv hiM); nlinarith⟩

private abbrev JetIv := Iv × Iv × Iv × Iv

private def jadd (A B : JetIv) : JetIv :=
  (iadd A.1 B.1, iadd A.2.1 B.2.1, iadd A.2.2.1 B.2.2.1, iadd A.2.2.2 B.2.2.2)

private def jmul (A B : JetIv) : JetIv :=
  (imul A.1 B.1,
   iadd (imul A.2.1 B.1) (imul A.1 B.2.1),
   iadd (iadd (imul A.2.2.1 B.1) (iscl 2 (imul A.2.1 B.2.1))) (imul A.1 B.2.2.1),
   iadd (iadd (imul A.2.2.2 B.1) (iscl 3 (imul A.2.2.1 B.2.1)))
        (iadd (iscl 3 (imul A.2.1 B.2.2.1)) (imul A.1 B.2.2.2)))

set_option maxRecDepth 4096 in
private def evalIv (e1 e2 e3 f1 f2 P Q S : Iv) : Iv × Iv :=
  let bx0 := iadd (iscl 2 f1) (imul S P)
  let by0 := isub (iscl 2 f2) Q
  let v0_0 := ineg (imul e3 by0)
  let v1_0 := imul e3 bx0
  let v2_0 := isub (imul e1 by0) (imul e2 bx0)
  let de1 := imul v0_0 e1
  let de2 := imul v1_0 e2
  let de3 := imul v2_0 e3
  let df1 := iscl 2 (imul v0_0 f1)
  let df2 := iscl 2 (imul v1_0 f2)
  let dP := isub (imul (imul S v0_0) P) (imul v1_0 Q)
  let dQ := iadd (imul (imul S v0_0) Q) (imul v1_0 P)
  let bx1 := iadd (iscl 2 df1) (imul S dP)
  let by1 := isub (iscl 2 df2) dQ
  let v0_1 := ineg (iadd (imul de3 by0) (imul e3 by1))
  let v1_1 := iadd (imul de3 bx0) (imul e3 bx1)
  let v2_1 := isub (iadd (imul de1 by0) (imul e1 by1)) (iadd (imul de2 bx0) (imul e2 bx1))
  let d2e1 := iadd (imul v0_1 e1) (imul v0_0 de1)
  let d2e2 := iadd (imul v1_1 e2) (imul v1_0 de2)
  let d2e3 := iadd (imul v2_1 e3) (imul v2_0 de3)
  let d2f1 := iscl 2 (iadd (imul v0_1 f1) (imul v0_0 df1))
  let d2f2 := iscl 2 (iadd (imul v1_1 f2) (imul v1_0 df2))
  let d2P := isub (imul S (iadd (imul v0_1 P) (imul v0_0 dP))) (iadd (imul v1_1 Q) (imul v1_0 dQ))
  let d2Q := iadd (imul S (iadd (imul v0_1 Q) (imul v0_0 dQ))) (iadd (imul v1_1 P) (imul v1_0 dP))
  let bx2 := iadd (iscl 2 d2f1) (imul S d2P)
  let by2 := isub (iscl 2 d2f2) d2Q
  let v0_2 := ineg (iadd (iadd (imul d2e3 by0) (iscl 2 (imul de3 by1))) (imul e3 by2))
  let v1_2 := iadd (iadd (imul d2e3 bx0) (iscl 2 (imul de3 bx1))) (imul e3 bx2)
  let v2_2 := isub (iadd (iadd (imul d2e1 by0) (iscl 2 (imul de1 by1))) (imul e1 by2))
                   (iadd (iadd (imul d2e2 bx0) (iscl 2 (imul de2 bx1))) (imul e2 bx2))
  let d3e1 := iadd (iadd (imul v0_2 e1) (iscl 2 (imul v0_1 de1))) (imul v0_0 d2e1)
  let d3e2 := iadd (iadd (imul v1_2 e2) (iscl 2 (imul v1_1 de2))) (imul v1_0 d2e2)
  let d3e3 := iadd (iadd (imul v2_2 e3) (iscl 2 (imul v2_1 de3))) (imul v2_0 d2e3)
  let d3f1 := iscl 2 (iadd (iadd (imul v0_2 f1) (iscl 2 (imul v0_1 df1))) (imul v0_0 d2f1))
  let d3f2 := iscl 2 (iadd (iadd (imul v1_2 f2) (iscl 2 (imul v1_1 df2))) (imul v1_0 d2f2))
  let d3P := isub (imul S (iadd (iadd (imul v0_2 P) (iscl 2 (imul v0_1 dP))) (imul v0_0 d2P)))
                  (iadd (iadd (imul v1_2 Q) (iscl 2 (imul v1_1 dQ))) (imul v1_0 d2Q))
  let d3Q := iadd (imul S (iadd (iadd (imul v0_2 Q) (iscl 2 (imul v0_1 dQ))) (imul v0_0 d2Q)))
                  (iadd (iadd (imul v1_2 P) (iscl 2 (imul v1_1 dP))) (imul v1_0 d2P))
  let Ja0 : JetIv := (e1, de1, d2e1, d3e1)
  let Ja1 : JetIv := (e2, de2, d2e2, d3e2)
  let Ja2 : JetIv := (e3, de3, d2e3, d3e3)
  let Jb0 : JetIv := (bx0, bx1, bx2, iadd (iscl 2 d3f1) (imul S d3P))
  let Jb1 : JetIv := (by0, by1, by2, isub (iscl 2 d3f2) d3Q)
  let G0 := jadd (jadd (jmul Ja0 Ja0) (jmul Ja1 Ja1)) (jmul Ja2 Ja2)
  let G1 := jadd (jmul Ja0 Jb0) (jmul Ja1 Jb1)
  let G2 := jadd (jmul Jb0 Jb0) (jmul Jb1 Jb1)
  let det := isub (iadd (imul G0.2.1 (isub (imul G1.2.2.1 G2.2.2.2) (imul G1.2.2.2 G2.2.2.1)))
                        (imul G0.2.2.2 (isub (imul G1.2.1 G2.2.2.1) (imul G1.2.2.1 G2.2.1))))
                  (imul G0.2.2.1 (isub (imul G1.2.1 G2.2.2.2) (imul G1.2.2.2 G2.2.1)))
  (v1_0, det)

set_option maxRecDepth 4096 in
private lemma cert_eval :
    let res := evalIv (16487, 16488) (13956, 13957) (12840, 12841)
                      (27182, 27183) (19477, 19478)
                      (28902, 28907) (10005, 10009) (22360, 22361)
    0 < res.1.1 ∧ res.2.2 < -D := by
  decide

/-! Elementary Taylor bounds for `exp`, `cos`, `sin`, and `√5`. -/

private lemma exp_tail_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    ∑ i ∈ Finset.range 9, x ^ i / (i.factorial : ℝ) ≤ exp x ∧
    exp x ≤ ∑ i ∈ Finset.range 9, x ^ i / (i.factorial : ℝ) +
      x ^ 9 * (5 : ℝ) / (4 * (Nat.factorial 9 : ℝ)) := by
  have hsum : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum
  have hsplit : ∑ i ∈ Finset.range 9, x ^ i / (i.factorial : ℝ) +
      ∑' j : ℕ, x ^ (j + 9) / ((j + 9).factorial : ℝ) = exp x := by
    have htail : Summable (fun j : ℕ => x ^ (j + 9) / ((j + 9).factorial : ℝ)) :=
      (summable_nat_add_iff 9).mpr (Real.summable_pow_div_factorial x)
    rw [← hsum.tsum_eq, (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add 9]
  have htail_nn : 0 ≤ ∑' j : ℕ, x ^ (j + 9) / ((j + 9).factorial : ℝ) :=
    tsum_nonneg fun j => by positivity
  have hfac (j : ℕ) : Nat.factorial 9 * 10 ^ j ≤ (j + 9).factorial := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show j + 1 + 9 = (j + 9) + 1 by omega, Nat.factorial_succ, pow_succ]
      calc Nat.factorial 9 * (10 ^ j * 10)
          = (Nat.factorial 9 * 10 ^ j) * 10 := by ring
        _ ≤ (j + 9).factorial * 10 := Nat.mul_le_mul_right 10 ih
        _ ≤ (j + 9).factorial * (j + 9 + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (j + 9 + 1) * (j + 9).factorial := by ring
  have hgeom : HasSum (fun j : ℕ => (x ^ 9 / (Nat.factorial 9 : ℝ)) * (x / 10) ^ j)
      ((x ^ 9 / (Nat.factorial 9 : ℝ)) * (1 - x / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by linarith) (by linarith)).mul_left _
  have hterm (j : ℕ) : x ^ (j + 9) / ((j + 9).factorial : ℝ) ≤
      (x ^ 9 / (Nat.factorial 9 : ℝ)) * (x / 10) ^ j := by
    rw [pow_add, mul_comm (x ^ j), div_pow, ← mul_div_mul_comm]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast hfac j
  have htail_le : ∑' j : ℕ, x ^ (j + 9) / ((j + 9).factorial : ℝ) ≤
      x ^ 9 * (5 : ℝ) / (4 * (Nat.factorial 9 : ℝ)) := by
    have hts : Summable (fun j : ℕ => x ^ (j + 9) / ((j + 9).factorial : ℝ)) :=
      (summable_nat_add_iff 9).mpr (Real.summable_pow_div_factorial x)
    calc ∑' j : ℕ, x ^ (j + 9) / ((j + 9).factorial : ℝ)
        ≤ (x ^ 9 / (Nat.factorial 9 : ℝ)) * (1 - x / 10)⁻¹ :=
          hasSum_le hterm hts.hasSum hgeom
      _ ≤ (x ^ 9 / (Nat.factorial 9 : ℝ)) * (5 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (4 / 5 : ℝ) ≤ 1 - x / 10 := by linarith
          have h2 : (1 - x / 10)⁻¹ ≤ (4 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
          norm_num at h2; exact h2
      _ = x ^ 9 * (5 : ℝ) / (4 * (Nat.factorial 9 : ℝ)) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma exp_taylor_in {t lo hi : ℝ} {iv : Iv} (hlo0 : 0 ≤ lo) (hhi2 : hi ≤ 2)
    (ht1 : lo ≤ t) (ht2 : t ≤ hi)
    (h1 : (iv.1 : ℝ) / D ≤ ∑ i ∈ Finset.range 9, lo ^ i / (i.factorial : ℝ))
    (h2 : ∑ i ∈ Finset.range 9, hi ^ i / (i.factorial : ℝ) +
      hi ^ 9 * (5 : ℝ) / (4 * (Nat.factorial 9 : ℝ)) ≤ (iv.2 : ℝ) / D) : In (exp t) iv := by
  have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hlow := (exp_tail_bounds hlo0 (ht1.trans (ht2.trans hhi2))).1
  have hupp := (exp_tail_bounds (hlo0.trans (ht1.trans ht2)) hhi2).2
  have he1 : exp lo ≤ exp t := Real.exp_le_exp.mpr ht1
  have he2 : exp t ≤ exp hi := Real.exp_le_exp.mpr ht2
  exact ⟨by have := (div_le_iff₀ hD).mp (h1.trans (hlow.trans he1)); linarith,
         by have := (le_div_iff₀ hD).mp ((he2.trans hupp).trans h2); linarith⟩

private lemma sqrt5_in : In √5 (22360, 22361) := by
  constructor
  · have h : (22360 : ℝ) ^ 2 ≤ ((D : ℝ) * √5) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num [D]
    exact le_of_sq_le_sq h (by positivity)
  · have h : ((D : ℝ) * √5) ^ 2 ≤ (22361 : ℝ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num [D]
    exact le_of_sq_le_sq h (by norm_num)

private lemma cossin_taylor {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)| ≤ y ^ 6 * 7 / (6 * 720) ∧
    |sin y - (y - y ^ 3 / 6 + y ^ 5 / 120)| ≤ y ^ 6 * 7 / (6 * 720) := by
  let z : ℂ := (y : ℂ) * Complex.I
  have hnorm : ‖z‖ = y := by simp [z, abs_of_nonneg hy0]
  have hb := Complex.exp_bound (x := z) (n := 6) (by rw [hnorm]; exact hy1) (by decide)
  have hexp : Complex.exp z = (cos y : ℂ) + (sin y : ℂ) * Complex.I := by
    simp [z, Complex.exp_mul_I]
  have hsum_re : (∑ i ∈ Finset.range 6, z ^ i / (i.factorial : ℂ)).re =
      1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    simp [Finset.sum_range_succ, z, pow_succ]; ring
  have hsum_im : (∑ i ∈ Finset.range 6, z ^ i / (i.factorial : ℂ)).im =
      y - y ^ 3 / 6 + y ^ 5 / 120 := by
    simp [Finset.sum_range_succ, z, pow_succ]; ring
  rw [hexp, hnorm] at hb
  have hre : |cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)| ≤
      ‖((cos y : ℂ) + (sin y : ℂ) * Complex.I) -
        ∑ i ∈ Finset.range 6, z ^ i / (i.factorial : ℂ)‖ := by
    have h := Complex.abs_re_le_norm
      (((cos y : ℂ) + (sin y : ℂ) * Complex.I) - ∑ i ∈ Finset.range 6, z ^ i / (i.factorial : ℂ))
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero, hsum_re] at h
    exact h
  have him : |sin y - (y - y ^ 3 / 6 + y ^ 5 / 120)| ≤
      ‖((cos y : ℂ) + (sin y : ℂ) * Complex.I) -
        ∑ i ∈ Finset.range 6, z ^ i / (i.factorial : ℂ)‖ := by
    have h := Complex.abs_im_le_norm
      (((cos y : ℂ) + (sin y : ℂ) * Complex.I) - ∑ i ∈ Finset.range 6, z ^ i / (i.factorial : ℂ))
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero,
      zero_add, hsum_im] at h
    exact h
  have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num
  have hbd : y ^ 6 * ((Nat.succ 6 : ℝ) * ((Nat.factorial 6 : ℝ) * ((6 : ℕ) : ℝ))⁻¹) =
      y ^ 6 * 7 / (6 * 720) := by
    rw [hfac]; push_cast; ring
  rw [hbd] at hb
  exact ⟨hre.trans hb, him.trans hb⟩

private lemma cos_in {y : ℝ} (h1 : 1 / 3 - rad ≤ y) (h2 : y ≤ 1 / 3 + rad) :
    In (cos y) (9449, 9450) := by
  have hy0 : 0 ≤ y := by unfold rad at h1; linarith
  have hy1 : y ≤ 1 := by unfold rad at h2; linarith
  have hc := (cossin_taylor hy0 hy1).1
  have hy_lo : (333332 : ℝ) / 1000000 ≤ y := by unfold rad at h1; linarith
  have hy_hi : y ≤ (333335 : ℝ) / 1000000 := by unfold rad at h2; linarith
  have hsq_lo : (333332 / 1000000 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
  have hsq_hi : y ^ 2 ≤ (333335 / 1000000 : ℝ) ^ 2 := by nlinarith
  have h4_lo : (333332 / 1000000 : ℝ) ^ 4 ≤ y ^ 4 := by nlinarith
  have h4_hi : y ^ 4 ≤ (333335 / 1000000 : ℝ) ^ 4 := by nlinarith
  have h6_hi : y ^ 6 ≤ (333335 / 1000000 : ℝ) ^ 6 := by nlinarith
  have hpoly := abs_le.mp hc
  constructor <;> [norm_num [D] at *; norm_num [D] at *] <;> nlinarith

private lemma sin_in {y : ℝ} (h1 : 1 / 3 - rad ≤ y) (h2 : y ≤ 1 / 3 + rad) :
    In (sin y) (3271, 3272) := by
  have hy0 : 0 ≤ y := by unfold rad at h1; linarith
  have hy1 : y ≤ 1 := by unfold rad at h2; linarith
  have hs := (cossin_taylor hy0 hy1).2
  have hy_lo : (333332 : ℝ) / 1000000 ≤ y := by unfold rad at h1; linarith
  have hy_hi : y ≤ (333335 : ℝ) / 1000000 := by unfold rad at h2; linarith
  have h3_lo : (333332 / 1000000 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy_lo 3
  have h3_hi : y ^ 3 ≤ (333335 / 1000000 : ℝ) ^ 3 := pow_le_pow_left₀ hy0 hy_hi 3
  have h5_lo : (333332 / 1000000 : ℝ) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy_lo 5
  have h5_hi : y ^ 5 ≤ (333335 / 1000000 : ℝ) ^ 5 := pow_le_pow_left₀ hy0 hy_hi 5
  have h6_hi : y ^ 6 ≤ (333335 / 1000000 : ℝ) ^ 6 := pow_le_pow_left₀ hy0 hy_hi 6
  have hpoly := abs_le.mp hs
  constructor <;> [norm_num [D] at *; norm_num [D] at *] <;> nlinarith

/-! Calculus of the 8-generator differential algebra along `V = tangent a b`. -/

private def E1 (p : Point) := exp (p 0)
private def E2 (p : Point) := exp (p 1)
private def E3 (p : Point) := exp (p 2)
private def F1 (p : Point) := exp (2 * p 0)
private def F2 (p : Point) := exp (2 * p 1)
private def Pf (p : Point) := exp (√5 * p 0) * cos (p 1)
private def Qf (p : Point) := exp (√5 * p 0) * sin (p 1)
private def bx (p : Point) := 2 * F1 p + √5 * Pf p
private def byf (p : Point) := 2 * F2 p - Qf p

private lemma partials_a : Partials a E1 E2 E3 := by
  unfold a E1 E2 E3
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

private lemma partials_b : Partials b bx byf (fun _ => 0) := by
  unfold b bx byf F1 F2 Pf Qf
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

private lemma tangent_eq (p : Point) :
    tangent a b p = ![-(E3 p * byf p), E3 p * bx p, E1 p * byf p - E2 p * bx p] := by
  rw [tangent, partials_a.grad, partials_b.grad, cross_apply]
  funext i; fin_cases i <;> simp [E1, E2, E3]

private abbrev W := tangent a b

private lemma along_E1 : Along W E1 (fun p => W p 0 * E1 p) := by
  refine ⟨fun p => by unfold E1; exact (anaCoord analyticAt_id 0).rexp, fun p => ?_⟩
  rw [D_grad _ (by unfold E1; exact (anaCoord analyticAt_id 0).rexp)]
  have hg : gradient E1 p = ![E1 p, 0, 0] := by
    have : Partials E1 E1 (fun _ => 0) (fun _ => 0) := by
      unfold E1; constructor <;> funext q <;> apply coordinate_of_deriv <;>
        simp [Function.update] <;> compute_derivative
    exact this.grad p
  rw [hg, dot₃]; simp [W]; ring

private lemma along_E2 : Along W E2 (fun p => W p 1 * E2 p) := by
  refine ⟨fun p => by unfold E2; exact (anaCoord analyticAt_id 1).rexp, fun p => ?_⟩
  rw [D_grad _ (by unfold E2; exact (anaCoord analyticAt_id 1).rexp)]
  have hg : gradient E2 p = ![0, E2 p, 0] := by
    have : Partials E2 (fun _ => 0) E2 (fun _ => 0) := by
      unfold E2; constructor <;> funext q <;> apply coordinate_of_deriv <;>
        simp [Function.update] <;> compute_derivative
    exact this.grad p
  rw [hg, dot₃]; simp [W]; ring

private lemma along_E3 : Along W E3 (fun p => W p 2 * E3 p) := by
  refine ⟨fun p => by unfold E3; exact (anaCoord analyticAt_id 2).rexp, fun p => ?_⟩
  rw [D_grad _ (by unfold E3; exact (anaCoord analyticAt_id 2).rexp)]
  have hg : gradient E3 p = ![0, 0, E3 p] := by
    have : Partials E3 (fun _ => 0) (fun _ => 0) E3 := by
      unfold E3; constructor <;> funext q <;> apply coordinate_of_deriv <;>
        simp [Function.update] <;> compute_derivative
    exact this.grad p
  rw [hg, dot₃]; simp [W]; ring

private lemma along_F1 : Along W F1 (fun p => 2 * (W p 0 * F1 p)) := by
  have ha : ∀ p, AnalyticAt ℝ F1 p := fun p => (analyticAt_const.mul (anaCoord analyticAt_id 0)).rexp
  refine ⟨ha, fun p => ?_⟩
  rw [D_grad _ (ha p)]
  have hg : gradient F1 p = ![2 * F1 p, 0, 0] := by
    have : Partials F1 (fun q => 2 * F1 q) (fun _ => 0) (fun _ => 0) := by
      unfold F1; constructor <;> funext q <;> apply coordinate_of_deriv <;>
        simp [Function.update] <;> compute_derivative
    exact this.grad p
  rw [hg, dot₃]; simp [W]; ring

private lemma along_F2 : Along W F2 (fun p => 2 * (W p 1 * F2 p)) := by
  have ha : ∀ p, AnalyticAt ℝ F2 p := fun p => (analyticAt_const.mul (anaCoord analyticAt_id 1)).rexp
  refine ⟨ha, fun p => ?_⟩
  rw [D_grad _ (ha p)]
  have hg : gradient F2 p = ![0, 2 * F2 p, 0] := by
    have : Partials F2 (fun _ => 0) (fun q => 2 * F2 q) (fun _ => 0) := by
      unfold F2; constructor <;> funext q <;> apply coordinate_of_deriv <;>
        simp [Function.update] <;> compute_derivative
    exact this.grad p
  rw [hg, dot₃]; simp [W]; ring

private lemma along_Pf : Along W Pf (fun p => √5 * W p 0 * Pf p - W p 1 * Qf p) := by
  have ha : ∀ p, AnalyticAt ℝ Pf p := fun p =>
    ((analyticAt_const.mul (anaCoord analyticAt_id 0)).rexp).mul
      (Real.analyticAt_cos.comp (anaCoord analyticAt_id 1))
  refine ⟨ha, fun p => ?_⟩
  rw [D_grad _ (ha p)]
  have hg : gradient Pf p = ![√5 * Pf p, -Qf p, 0] := by
    have : Partials Pf (fun q => √5 * Pf q) (fun q => -Qf q) (fun _ => 0) := by
      unfold Pf Qf; constructor <;> funext q <;> apply coordinate_of_deriv <;>
        simp [Function.update] <;> compute_derivative
    exact this.grad p
  rw [hg, dot₃]; simp [W]; ring

private lemma along_Qf : Along W Qf (fun p => √5 * W p 0 * Qf p + W p 1 * Pf p) := by
  have ha : ∀ p, AnalyticAt ℝ Qf p := fun p =>
    ((analyticAt_const.mul (anaCoord analyticAt_id 0)).rexp).mul
      (Real.analyticAt_sin.comp (anaCoord analyticAt_id 1))
  refine ⟨ha, fun p => ?_⟩
  rw [D_grad _ (ha p)]
  have hg : gradient Qf p = ![√5 * Qf p, Pf p, 0] := by
    have : Partials Qf (fun q => √5 * Qf q) Pf (fun _ => 0) := by
      unfold Pf Qf; constructor <;> funext q <;> apply coordinate_of_deriv <;>
        simp [Function.update] <;> compute_derivative
    exact this.grad p
  rw [hg, dot₃]; simp [W]; ring

private lemma along_neg {f F : Scalar} (h : Along W f F) :
    Along W (fun p => -f p) (fun p => -F p) :=
  ⟨fun p => (h.ana p).neg, fun p => by
    have := ((Along.const W (-1)).mul h).slope p
    have he : (fun x => -1 * f x) = fun x => -f x := funext fun _ => by ring
    rw [he] at this
    exact this.trans (by ring)⟩

private lemma jmulA {f0 f1 f2 f3 g0 g1 g2 g3 : Scalar}
    (hf0 : Along W f0 f1) (hf1 : Along W f1 f2) (hf2 : Along W f2 f3)
    (hg0 : Along W g0 g1) (hg1 : Along W g1 g2) (hg2 : Along W g2 g3) :
    Along W (fun q => f0 q * g0 q) (fun q => f1 q * g0 q + f0 q * g1 q) ∧
    Along W (fun q => f1 q * g0 q + f0 q * g1 q)
      (fun q => (f2 q * g0 q + 2 * (f1 q * g1 q)) + f0 q * g2 q) ∧
    Along W (fun q => (f2 q * g0 q + 2 * (f1 q * g1 q)) + f0 q * g2 q)
      (fun q => ((f3 q * g0 q + 3 * (f2 q * g1 q)) + (3 * (f1 q * g2 q) + f0 q * g3 q))) := by
  have p1 := hf0.mul hg0
  have p2 : Along W (fun q => f1 q * g0 q + f0 q * g1 q)
      (fun q => (f2 q * g0 q + 2 * (f1 q * g1 q)) + f0 q * g2 q) :=
    ((hf1.mul hg0).add (hf0.mul hg1)).change fun _ => by ring
  have p3 : Along W (fun q => (f2 q * g0 q + 2 * (f1 q * g1 q)) + f0 q * g2 q)
      (fun q => ((f3 q * g0 q + 3 * (f2 q * g1 q)) + (3 * (f1 q * g2 q) + f0 q * g3 q))) :=
    (((hf2.mul hg0).add ((hf1.mul hg1).times 2)).add (hf0.mul hg2)).change fun _ => by ring
  exact ⟨p1, p2, p3⟩

private lemma along_det (p : Point) :
    ∃ v1_r det_r : ℝ,
      v1_r = tangent a b p 1 ∧
      det_r = volume a b p ∧
      (∀ {e1 e2 e3 f1 f2 P Q S : Iv},
        In (E1 p) e1 → In (E2 p) e2 → In (E3 p) e3 →
        In (F1 p) f1 → In (F2 p) f2 → In (Pf p) P → In (Qf p) Q → In √5 S →
        In v1_r (evalIv e1 e2 e3 f1 f2 P Q S).1 ∧
        In det_r (evalIv e1 e2 e3 f1 f2 P Q S).2) := by
  -- Step 0 & 1
  let hbx0 : Scalar := fun q => 2 * F1 q + √5 * Pf q
  let hby0 : Scalar := fun q => 2 * F2 q - Qf q
  have hbx0_eq : hbx0 = bx := rfl
  have hby0_eq : hby0 = byf := rfl
  let de1 : Scalar := fun q => W q 0 * E1 q
  let de2 : Scalar := fun q => W q 1 * E2 q
  let de3 : Scalar := fun q => W q 2 * E3 q
  let df1 : Scalar := fun q => 2 * (W q 0 * F1 q)
  let df2 : Scalar := fun q => 2 * (W q 1 * F2 q)
  let dP : Scalar := fun q => √5 * W q 0 * Pf q - W q 1 * Qf q
  let dQ : Scalar := fun q => √5 * W q 0 * Qf q + W q 1 * Pf q
  let bx1 : Scalar := fun q => 2 * df1 q + √5 * dP q
  let by1 : Scalar := fun q => 2 * df2 q - dQ q
  have hA_bx0 : Along W bx bx1 := (along_F1.times 2).add (along_Pf.times √5)
  have hA_by0 : Along W byf by1 := (along_F2.times 2).sub along_Qf
  let v0_1 : Scalar := fun q => -(de3 q * byf q + E3 q * by1 q)
  let v1_1 : Scalar := fun q => de3 q * bx q + E3 q * bx1 q
  let v2_1 : Scalar := fun q => (de1 q * byf q + E1 q * by1 q) - (de2 q * bx q + E2 q * bx1 q)
  have hA_v0 : Along W (fun q => W q 0) v0_1 := by
    have : (fun q => W q 0) = fun q => -(E3 q * byf q) := funext fun q => congrFun (tangent_eq q) 0
    rw [this]; exact along_neg (along_E3.mul hA_by0)
  have hA_v1 : Along W (fun q => W q 1) v1_1 := by
    have : (fun q => W q 1) = fun q => E3 q * bx q := funext fun q => congrFun (tangent_eq q) 1
    rw [this]; exact along_E3.mul hA_bx0
  have hA_v2 : Along W (fun q => W q 2) v2_1 := by
    have : (fun q => W q 2) = fun q => E1 q * byf q - E2 q * bx q :=
      funext fun q => congrFun (tangent_eq q) 2
    rw [this]; exact (along_E1.mul hA_by0).sub (along_E2.mul hA_bx0)
  -- Step 2
  let d2e1 : Scalar := fun q => v0_1 q * E1 q + W q 0 * de1 q
  let d2e2 : Scalar := fun q => v1_1 q * E2 q + W q 1 * de2 q
  let d2e3 : Scalar := fun q => v2_1 q * E3 q + W q 2 * de3 q
  let d2f1 : Scalar := fun q => 2 * (v0_1 q * F1 q + W q 0 * df1 q)
  let d2f2 : Scalar := fun q => 2 * (v1_1 q * F2 q + W q 1 * df2 q)
  let d2P : Scalar := fun q => √5 * (v0_1 q * Pf q + W q 0 * dP q) - (v1_1 q * Qf q + W q 1 * dQ q)
  let d2Q : Scalar := fun q => √5 * (v0_1 q * Qf q + W q 0 * dQ q) + (v1_1 q * Pf q + W q 1 * dP q)
  have hA_de1 : Along W de1 d2e1 := hA_v0.mul along_E1
  have hA_de2 : Along W de2 d2e2 := hA_v1.mul along_E2
  have hA_de3 : Along W de3 d2e3 := hA_v2.mul along_E3
  have hA_df1 : Along W df1 d2f1 := (hA_v0.mul along_F1).times 2
  have hA_df2 : Along W df2 d2f2 := (hA_v1.mul along_F2).times 2
  have hA_dP : Along W dP d2P := by
    convert ((hA_v0.mul along_Pf).times √5).sub (hA_v1.mul along_Qf) using 1
    funext x; dsimp only [dP]; ring
  have hA_dQ : Along W dQ d2Q := by
    convert ((hA_v0.mul along_Qf).times √5).add (hA_v1.mul along_Pf) using 1
    funext x; dsimp only [dQ]; ring
  let bx2 : Scalar := fun q => 2 * d2f1 q + √5 * d2P q
  let by2 : Scalar := fun q => 2 * d2f2 q - d2Q q
  have hA_bx1 : Along W bx1 bx2 := (hA_df1.times 2).add (hA_dP.times √5)
  have hA_by1 : Along W by1 by2 := (hA_df2.times 2).sub hA_dQ
  let v0_2 : Scalar := fun q => -((d2e3 q * byf q + 2 * (de3 q * by1 q)) + E3 q * by2 q)
  let v1_2 : Scalar := fun q => (d2e3 q * bx q + 2 * (de3 q * bx1 q)) + E3 q * bx2 q
  let v2_2 : Scalar := fun q =>
    ((d2e1 q * byf q + 2 * (de1 q * by1 q)) + E1 q * by2 q) -
    ((d2e2 q * bx q + 2 * (de2 q * bx1 q)) + E2 q * bx2 q)
  have hA_v0_1 : Along W v0_1 v0_2 :=
    (along_neg ((hA_de3.mul hA_by0).add (along_E3.mul hA_by1))).change fun _ => by ring
  have hA_v1_1 : Along W v1_1 v1_2 :=
    ((hA_de3.mul hA_bx0).add (along_E3.mul hA_bx1)).change fun _ => by ring
  have hA_v2_1 : Along W v2_1 v2_2 :=
    (((hA_de1.mul hA_by0).add (along_E1.mul hA_by1)).sub
     ((hA_de2.mul hA_bx0).add (along_E2.mul hA_bx1))).change fun _ => by ring
  -- Step 3
  let d3e1 : Scalar := fun q => (v0_2 q * E1 q + 2 * (v0_1 q * de1 q)) + W q 0 * d2e1 q
  let d3e2 : Scalar := fun q => (v1_2 q * E2 q + 2 * (v1_1 q * de2 q)) + W q 1 * d2e2 q
  let d3e3 : Scalar := fun q => (v2_2 q * E3 q + 2 * (v2_1 q * de3 q)) + W q 2 * d2e3 q
  let d3f1 : Scalar := fun q => 2 * ((v0_2 q * F1 q + 2 * (v0_1 q * df1 q)) + W q 0 * d2f1 q)
  let d3f2 : Scalar := fun q => 2 * ((v1_2 q * F2 q + 2 * (v1_1 q * df2 q)) + W q 1 * d2f2 q)
  let d3P : Scalar := fun q =>
    √5 * ((v0_2 q * Pf q + 2 * (v0_1 q * dP q)) + W q 0 * d2P q) -
    ((v1_2 q * Qf q + 2 * (v1_1 q * dQ q)) + W q 1 * d2Q q)
  let d3Q : Scalar := fun q =>
    √5 * ((v0_2 q * Qf q + 2 * (v0_1 q * dQ q)) + W q 0 * d2Q q) +
    ((v1_2 q * Pf q + 2 * (v1_1 q * dP q)) + W q 1 * d2P q)
  have hA_d2e1 : Along W d2e1 d3e1 := ((hA_v0_1.mul along_E1).add (hA_v0.mul hA_de1)).change fun _ => by ring
  have hA_d2e2 : Along W d2e2 d3e2 := ((hA_v1_1.mul along_E2).add (hA_v1.mul hA_de2)).change fun _ => by ring
  have hA_d2e3 : Along W d2e3 d3e3 := ((hA_v2_1.mul along_E3).add (hA_v2.mul hA_de3)).change fun _ => by ring
  have hA_d2f1 : Along W d2f1 d3f1 :=
    (((hA_v0_1.mul along_F1).add (hA_v0.mul hA_df1)).times 2).change fun _ => by ring
  have hA_d2f2 : Along W d2f2 d3f2 :=
    (((hA_v1_1.mul along_F2).add (hA_v1.mul hA_df2)).times 2).change fun _ => by ring
  have hA_d2P : Along W d2P d3P :=
    ((((hA_v0_1.mul along_Pf).add (hA_v0.mul hA_dP)).times √5).sub
     ((hA_v1_1.mul along_Qf).add (hA_v1.mul hA_dQ))).change fun _ => by ring
  have hA_d2Q : Along W d2Q d3Q :=
    ((((hA_v0_1.mul along_Qf).add (hA_v0.mul hA_dQ)).times √5).add
     ((hA_v1_1.mul along_Pf).add (hA_v1.mul hA_dP))).change fun _ => by ring
  let bx3 : Scalar := fun q => 2 * d3f1 q + √5 * d3P q
  let by3 : Scalar := fun q => 2 * d3f2 q - d3Q q
  have hA_bx2 : Along W bx2 bx3 := (hA_d2f1.times 2).add (hA_d2P.times √5)
  have hA_by2 : Along W by2 by3 := (hA_d2f2.times 2).sub hA_d2Q
  have ma0 := jmulA along_E1 hA_de1 hA_d2e1 along_E1 hA_de1 hA_d2e1
  have ma1 := jmulA along_E2 hA_de2 hA_d2e2 along_E2 hA_de2 hA_d2e2
  have ma2 := jmulA along_E3 hA_de3 hA_d2e3 along_E3 hA_de3 hA_d2e3
  have mb0 := jmulA along_E1 hA_de1 hA_d2e1 hA_bx0 hA_bx1 hA_bx2
  have mb1 := jmulA along_E2 hA_de2 hA_d2e2 hA_by0 hA_by1 hA_by2
  have mc0 := jmulA hA_bx0 hA_bx1 hA_bx2 hA_bx0 hA_bx1 hA_bx2
  have mc1 := jmulA hA_by0 hA_by1 hA_by2 hA_by0 hA_by1 hA_by2
  have hG0_1 := (ma0.1.add ma1.1).add ma2.1
  have hG0_2 := (ma0.2.1.add ma1.2.1).add ma2.2.1
  have hG0_3 := (ma0.2.2.add ma1.2.2).add ma2.2.2
  have hG1_1 := mb0.1.add mb1.1
  have hG1_2 := mb0.2.1.add mb1.2.1
  have hG1_3 := mb0.2.2.add mb1.2.2
  have hG2_1 := mc0.1.add mc1.1
  have hG2_2 := mc0.2.1.add mc1.2.1
  have hG2_3 := mc0.2.2.add mc1.2.2
  have hga : ∀ q, AnalyticAt ℝ a q := fun q =>
    ((anaCoord analyticAt_id 0).rexp.add (anaCoord analyticAt_id 1).rexp).add
      (anaCoord analyticAt_id 2).rexp
  have hgb : ∀ q, AnalyticAt ℝ b q := fun q =>
    ((analyticAt_const.mul (anaCoord analyticAt_id 0)).rexp.add
      (analyticAt_const.mul (anaCoord analyticAt_id 1)).rexp).add
      ((analyticAt_const.mul (anaCoord analyticAt_id 0)).rexp.mul
        (Real.analyticAt_cos.comp (anaCoord analyticAt_id 1)))
  have step_it {H : Point → Point} {i : Fin 3} {f0 f1 : Scalar}
      (hH : ∀ q, AnalyticAt ℝ H q) (he : ∀ q, H q i = f0 q) (hf : Along W f0 f1) :
      ∀ q, Z a b H q i = f1 q := fun q => by
    have hZ := (Slice.all hga hgb).derivative (mem_univ q) (i := i) (hH q) (hf.ana q) (fun y _ => he y)
    rw [one_mul, hf.slope q] at hZ
    exact hZ
  have hG0_eq : ∀ q, Flows.gram a b q 0 = (E1 q * E1 q + E2 q * E2 q) + E3 q * E3 q := fun q => by
    change gradient a q ⬝ᵥ gradient a q = _
    rw [partials_a.grad, dot₃]; simp [E1, E2, E3]
  have hG1_eq : ∀ q, Flows.gram a b q 1 = E1 q * bx q + E2 q * byf q := fun q => by
    change gradient a q ⬝ᵥ gradient b q = _
    rw [partials_a.grad, partials_b.grad, dot₃]; simp [E1, E2, E3]
  have hG2_eq : ∀ q, Flows.gram a b q 2 = bx q * bx q + byf q * byf q := fun q => by
    change gradient b q ⬝ᵥ gradient b q = _
    rw [partials_b.grad, dot₃]; simp
  have hf1_0 := step_it (fun q => anaGram (hga q) (hgb q)) hG0_eq hG0_1
  have hf1_1 := step_it (fun q => anaGram (hga q) (hgb q)) hG1_eq hG1_1
  have hf1_2 := step_it (fun q => anaGram (hga q) (hgb q)) hG2_eq hG2_1
  have hf2_0 := step_it (fun q => anaFirst (hga q) (hgb q)) hf1_0 hG0_2
  have hf2_1 := step_it (fun q => anaFirst (hga q) (hgb q)) hf1_1 hG1_2
  have hf2_2 := step_it (fun q => anaFirst (hga q) (hgb q)) hf1_2 hG2_2
  have hana2 : ∀ q, AnalyticAt ℝ (second a b) q := fun q => anaSecond (hga q) (hgb q)
  have hf3_0 := step_it hana2 hf2_0 hG0_3
  have hf3_1 := step_it hana2 hf2_1 hG1_3
  have hf3_2 := step_it hana2 hf2_2 hG2_3
  refine ⟨tangent a b p 1, volume a b p, rfl, rfl, ?_⟩
  intro e1 e2 e3 f1 f2 P Q S he1 he2 he3 hf1 hf2 hP hQ hS
  have hbx0i : In (bx p) (iadd (iscl 2 f1) (imul S P)) := (hf1.scl 2).add (hS.mul hP)
  have hby0i : In (byf p) (isub (iscl 2 f2) Q) := (hf2.scl 2).sub hQ
  have hv0_0i : In (W p 0) (ineg (imul e3 (isub (iscl 2 f2) Q))) := by
    have hW0 : W p 0 = -(E3 p * byf p) := by
      change tangent a b p 0 = _; rw [tangent_eq p]; simp only [Matrix.cons_val_zero]
    rw [hW0]; exact (he3.mul hby0i).neg
  have hv1_0i : In (W p 1) (imul e3 (iadd (iscl 2 f1) (imul S P))) := by
    have hW1 : W p 1 = E3 p * bx p := by
      change tangent a b p 1 = _; rw [tangent_eq p]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hW1]; exact he3.mul hbx0i
  have hv2_0i : In (W p 2) (isub (imul e1 (isub (iscl 2 f2) Q)) (imul e2 (iadd (iscl 2 f1) (imul S P)))) := by
    have hW2 : W p 2 = E1 p * byf p - E2 p * bx p := by
      change tangent a b p 2 = _; rw [tangent_eq p]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hW2]; exact (he1.mul hby0i).sub (he2.mul hbx0i)
  -- Soundness propagates identically through all let-bindings of evalIv
  refine ⟨hv1_0i, ?_⟩
  let bx0_iv := iadd (iscl 2 f1) (imul S P)
  let by0_iv := isub (iscl 2 f2) Q
  let v0_0_iv := ineg (imul e3 by0_iv)
  let v1_0_iv := imul e3 bx0_iv
  let v2_0_iv := isub (imul e1 by0_iv) (imul e2 bx0_iv)
  let de1_iv := imul v0_0_iv e1
  let de2_iv := imul v1_0_iv e2
  let de3_iv := imul v2_0_iv e3
  let df1_iv := iscl 2 (imul v0_0_iv f1)
  let df2_iv := iscl 2 (imul v1_0_iv f2)
  let dP_iv := isub (imul (imul S v0_0_iv) P) (imul v1_0_iv Q)
  let dQ_iv := iadd (imul (imul S v0_0_iv) Q) (imul v1_0_iv P)
  let bx1_iv := iadd (iscl 2 df1_iv) (imul S dP_iv)
  let by1_iv := isub (iscl 2 df2_iv) dQ_iv
  let v0_1_iv := ineg (iadd (imul de3_iv by0_iv) (imul e3 by1_iv))
  let v1_1_iv := iadd (imul de3_iv bx0_iv) (imul e3 bx1_iv)
  let v2_1_iv := isub (iadd (imul de1_iv by0_iv) (imul e1 by1_iv))
                      (iadd (imul de2_iv bx0_iv) (imul e2 bx1_iv))
  let d2e1_iv := iadd (imul v0_1_iv e1) (imul v0_0_iv de1_iv)
  let d2e2_iv := iadd (imul v1_1_iv e2) (imul v1_0_iv de2_iv)
  let d2e3_iv := iadd (imul v2_1_iv e3) (imul v2_0_iv de3_iv)
  let d2f1_iv := iscl 2 (iadd (imul v0_1_iv f1) (imul v0_0_iv df1_iv))
  let d2f2_iv := iscl 2 (iadd (imul v1_1_iv f2) (imul v1_0_iv df2_iv))
  let d2P_iv := isub (imul S (iadd (imul v0_1_iv P) (imul v0_0_iv dP_iv)))
                     (iadd (imul v1_1_iv Q) (imul v1_0_iv dQ_iv))
  let d2Q_iv := iadd (imul S (iadd (imul v0_1_iv Q) (imul v0_0_iv dQ_iv)))
                     (iadd (imul v1_1_iv P) (imul v1_0_iv dP_iv))
  let bx2_iv := iadd (iscl 2 d2f1_iv) (imul S d2P_iv)
  let by2_iv := isub (iscl 2 d2f2_iv) d2Q_iv
  let v0_2_iv := ineg (iadd (iadd (imul d2e3_iv by0_iv) (iscl 2 (imul de3_iv by1_iv)))
                            (imul e3 by2_iv))
  let v1_2_iv := iadd (iadd (imul d2e3_iv bx0_iv) (iscl 2 (imul de3_iv bx1_iv)))
                      (imul e3 bx2_iv)
  let v2_2_iv := isub (iadd (iadd (imul d2e1_iv by0_iv) (iscl 2 (imul de1_iv by1_iv)))
                            (imul e1 by2_iv))
                      (iadd (iadd (imul d2e2_iv bx0_iv) (iscl 2 (imul de2_iv bx1_iv)))
                            (imul e2 bx2_iv))
  let d3e1_iv := iadd (iadd (imul v0_2_iv e1) (iscl 2 (imul v0_1_iv de1_iv))) (imul v0_0_iv d2e1_iv)
  let d3e2_iv := iadd (iadd (imul v1_2_iv e2) (iscl 2 (imul v1_1_iv de2_iv))) (imul v1_0_iv d2e2_iv)
  let d3e3_iv := iadd (iadd (imul v2_2_iv e3) (iscl 2 (imul v2_1_iv de3_iv))) (imul v2_0_iv d2e3_iv)
  let d3f1_iv := iscl 2 (iadd (iadd (imul v0_2_iv f1) (iscl 2 (imul v0_1_iv df1_iv)))
                              (imul v0_0_iv d2f1_iv))
  let d3f2_iv := iscl 2 (iadd (iadd (imul v1_2_iv f2) (iscl 2 (imul v1_1_iv df2_iv)))
                              (imul v1_0_iv d2f2_iv))
  let d3P_iv := isub (imul S (iadd (iadd (imul v0_2_iv P) (iscl 2 (imul v0_1_iv dP_iv)))
                                   (imul v0_0_iv d2P_iv)))
                     (iadd (iadd (imul v1_2_iv Q) (iscl 2 (imul v1_1_iv dQ_iv)))
                           (imul v1_0_iv d2Q_iv))
  let d3Q_iv := iadd (imul S (iadd (iadd (imul v0_2_iv Q) (iscl 2 (imul v0_1_iv dQ_iv)))
                                   (imul v0_0_iv d2Q_iv)))
                     (iadd (iadd (imul v1_2_iv P) (iscl 2 (imul v1_1_iv dP_iv)))
                           (imul v1_0_iv d2P_iv))
  let bx3_iv := iadd (iscl 2 d3f1_iv) (imul S d3P_iv)
  let by3_iv := isub (iscl 2 d3f2_iv) d3Q_iv
  let Ja0_iv : JetIv := (e1, de1_iv, d2e1_iv, d3e1_iv)
  let Ja1_iv : JetIv := (e2, de2_iv, d2e2_iv, d3e2_iv)
  let Ja2_iv : JetIv := (e3, de3_iv, d2e3_iv, d3e3_iv)
  let Jb0_iv : JetIv := (bx0_iv, bx1_iv, bx2_iv, bx3_iv)
  let Jb1_iv : JetIv := (by0_iv, by1_iv, by2_iv, by3_iv)
  have hde1i : In (de1 p) de1_iv := hv0_0i.mul he1
  have hde2i : In (de2 p) de2_iv := hv1_0i.mul he2
  have hde3i : In (de3 p) de3_iv := hv2_0i.mul he3
  have hdf1i : In (df1 p) df1_iv := (hv0_0i.mul hf1).scl 2
  have hdf2i : In (df2 p) df2_iv := (hv1_0i.mul hf2).scl 2
  have hdPi : In (dP p) dP_iv := ((hS.mul hv0_0i).mul hP).sub (hv1_0i.mul hQ)
  have hdQi : In (dQ p) dQ_iv := ((hS.mul hv0_0i).mul hQ).add (hv1_0i.mul hP)
  have hbx1i : In (bx1 p) bx1_iv := (hdf1i.scl 2).add (hS.mul hdPi)
  have hby1i : In (by1 p) by1_iv := (hdf2i.scl 2).sub hdQi
  have hv0_1i : In (v0_1 p) v0_1_iv := ((hde3i.mul hby0i).add (he3.mul hby1i)).neg
  have hv1_1i : In (v1_1 p) v1_1_iv := (hde3i.mul hbx0i).add (he3.mul hbx1i)
  have hv2_1i : In (v2_1 p) v2_1_iv :=
    ((hde1i.mul hby0i).add (he1.mul hby1i)).sub ((hde2i.mul hbx0i).add (he2.mul hbx1i))
  have hd2e1i : In (d2e1 p) d2e1_iv := (hv0_1i.mul he1).add (hv0_0i.mul hde1i)
  have hd2e2i : In (d2e2 p) d2e2_iv := (hv1_1i.mul he2).add (hv1_0i.mul hde2i)
  have hd2e3i : In (d2e3 p) d2e3_iv := (hv2_1i.mul he3).add (hv2_0i.mul hde3i)
  have hd2f1i : In (d2f1 p) d2f1_iv := ((hv0_1i.mul hf1).add (hv0_0i.mul hdf1i)).scl 2
  have hd2f2i : In (d2f2 p) d2f2_iv := ((hv1_1i.mul hf2).add (hv1_0i.mul hdf2i)).scl 2
  have hd2Pi : In (d2P p) d2P_iv :=
    (hS.mul ((hv0_1i.mul hP).add (hv0_0i.mul hdPi))).sub ((hv1_1i.mul hQ).add (hv1_0i.mul hdQi))
  have hd2Qi : In (d2Q p) d2Q_iv :=
    (hS.mul ((hv0_1i.mul hQ).add (hv0_0i.mul hdQi))).add ((hv1_1i.mul hP).add (hv1_0i.mul hdPi))
  have hbx2i : In (bx2 p) bx2_iv := (hd2f1i.scl 2).add (hS.mul hd2Pi)
  have hby2i : In (by2 p) by2_iv := (hd2f2i.scl 2).sub hd2Qi
  have hv0_2i : In (v0_2 p) v0_2_iv :=
    (((hd2e3i.mul hby0i).add ((hde3i.mul hby1i).scl 2)).add (he3.mul hby2i)).neg
  have hv1_2i : In (v1_2 p) v1_2_iv :=
    ((hd2e3i.mul hbx0i).add ((hde3i.mul hbx1i).scl 2)).add (he3.mul hbx2i)
  have hv2_2i : In (v2_2 p) v2_2_iv :=
    (((hd2e1i.mul hby0i).add ((hde1i.mul hby1i).scl 2)).add (he1.mul hby2i)).sub
    (((hd2e2i.mul hbx0i).add ((hde2i.mul hbx1i).scl 2)).add (he2.mul hbx2i))
  have hd3e1i : In (d3e1 p) d3e1_iv :=
    ((hv0_2i.mul he1).add ((hv0_1i.mul hde1i).scl 2)).add (hv0_0i.mul hd2e1i)
  have hd3e2i : In (d3e2 p) d3e2_iv :=
    ((hv1_2i.mul he2).add ((hv1_1i.mul hde2i).scl 2)).add (hv1_0i.mul hd2e2i)
  have hd3e3i : In (d3e3 p) d3e3_iv :=
    ((hv2_2i.mul he3).add ((hv2_1i.mul hde3i).scl 2)).add (hv2_0i.mul hd2e3i)
  have hd3f1i : In (d3f1 p) d3f1_iv :=
    (((hv0_2i.mul hf1).add ((hv0_1i.mul hdf1i).scl 2)).add (hv0_0i.mul hd2f1i)).scl 2
  have hd3f2i : In (d3f2 p) d3f2_iv :=
    (((hv1_2i.mul hf2).add ((hv1_1i.mul hdf2i).scl 2)).add (hv1_0i.mul hd2f2i)).scl 2
  have hd3Pi : In (d3P p) d3P_iv :=
    (hS.mul (((hv0_2i.mul hP).add ((hv0_1i.mul hdPi).scl 2)).add (hv0_0i.mul hd2Pi))).sub
    (((hv1_2i.mul hQ).add ((hv1_1i.mul hdQi).scl 2)).add (hv1_0i.mul hd2Qi))
  have hd3Qi : In (d3Q p) d3Q_iv :=
    (hS.mul (((hv0_2i.mul hQ).add ((hv0_1i.mul hdQi).scl 2)).add (hv0_0i.mul hd2Qi))).add
    (((hv1_2i.mul hP).add ((hv1_1i.mul hdPi).scl 2)).add (hv1_0i.mul hd2Pi))
  have hbx3i : In (bx3 p) bx3_iv := (hd3f1i.scl 2).add (hS.mul hd3Pi)
  have hby3i : In (by3 p) by3_iv := (hd3f2i.scl 2).sub hd3Qi
  have ijmul {x0 x1 x2 x3 y0 y1 y2 y3 : ℝ} (A B : JetIv)
      (ha : In x0 A.1 ∧ In x1 A.2.1 ∧ In x2 A.2.2.1 ∧ In x3 A.2.2.2)
      (hb : In y0 B.1 ∧ In y1 B.2.1 ∧ In y2 B.2.2.1 ∧ In y3 B.2.2.2) :
      In (x0 * y0) (jmul A B).1 ∧
      In (x1 * y0 + x0 * y1) (jmul A B).2.1 ∧
      In ((x2 * y0 + 2 * (x1 * y1)) + x0 * y2) (jmul A B).2.2.1 ∧
      In ((x3 * y0 + 3 * (x2 * y1)) + (3 * (x1 * y2) + x0 * y3)) (jmul A B).2.2.2 :=
    ⟨ha.1.mul hb.1, (ha.2.1.mul hb.1).add (ha.1.mul hb.2.1),
     ((ha.2.2.1.mul hb.1).add ((ha.2.1.mul hb.2.1).scl 2)).add (ha.1.mul hb.2.2.1),
     ((ha.2.2.2.mul hb.1).add ((ha.2.2.1.mul hb.2.1).scl 3)).add
       (((ha.2.1.mul hb.2.2.1).scl 3).add (ha.1.mul hb.2.2.2))⟩
  have ijadd {x0 x1 x2 x3 y0 y1 y2 y3 : ℝ} (A B : JetIv)
      (ha : In x0 A.1 ∧ In x1 A.2.1 ∧ In x2 A.2.2.1 ∧ In x3 A.2.2.2)
      (hb : In y0 B.1 ∧ In y1 B.2.1 ∧ In y2 B.2.2.1 ∧ In y3 B.2.2.2) :
      In (x0 + y0) (jadd A B).1 ∧ In (x1 + y1) (jadd A B).2.1 ∧
      In (x2 + y2) (jadd A B).2.2.1 ∧ In (x3 + y3) (jadd A B).2.2.2 :=
    ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, ha.2.2.1.add hb.2.2.1, ha.2.2.2.add hb.2.2.2⟩
  have jJa0 : In (E1 p) Ja0_iv.1 ∧ In (de1 p) Ja0_iv.2.1 ∧ In (d2e1 p) Ja0_iv.2.2.1 ∧ In (d3e1 p) Ja0_iv.2.2.2 :=
    ⟨he1, hde1i, hd2e1i, hd3e1i⟩
  have jJa1 : In (E2 p) Ja1_iv.1 ∧ In (de2 p) Ja1_iv.2.1 ∧ In (d2e2 p) Ja1_iv.2.2.1 ∧ In (d3e2 p) Ja1_iv.2.2.2 :=
    ⟨he2, hde2i, hd2e2i, hd3e2i⟩
  have jJa2 : In (E3 p) Ja2_iv.1 ∧ In (de3 p) Ja2_iv.2.1 ∧ In (d2e3 p) Ja2_iv.2.2.1 ∧ In (d3e3 p) Ja2_iv.2.2.2 :=
    ⟨he3, hde3i, hd2e3i, hd3e3i⟩
  have jJb0 : In (bx p) Jb0_iv.1 ∧ In (bx1 p) Jb0_iv.2.1 ∧ In (bx2 p) Jb0_iv.2.2.1 ∧ In (bx3 p) Jb0_iv.2.2.2 :=
    ⟨hbx0i, hbx1i, hbx2i, hbx3i⟩
  have jJb1 : In (byf p) Jb1_iv.1 ∧ In (by1 p) Jb1_iv.2.1 ∧ In (by2 p) Jb1_iv.2.2.1 ∧ In (by3 p) Jb1_iv.2.2.2 :=
    ⟨hby0i, hby1i, hby2i, hby3i⟩
  let G0_iv := jadd (jadd (jmul Ja0_iv Ja0_iv) (jmul Ja1_iv Ja1_iv)) (jmul Ja2_iv Ja2_iv)
  let G1_iv := jadd (jmul Ja0_iv Jb0_iv) (jmul Ja1_iv Jb1_iv)
  let G2_iv := jadd (jmul Jb0_iv Jb0_iv) (jmul Jb1_iv Jb1_iv)
  have jG0 := ijadd _ _ (ijadd _ _ (ijmul Ja0_iv Ja0_iv jJa0 jJa0) (ijmul Ja1_iv Ja1_iv jJa1 jJa1))
    (ijmul Ja2_iv Ja2_iv jJa2 jJa2)
  have jG1 := ijadd _ _ (ijmul Ja0_iv Jb0_iv jJa0 jJb0) (ijmul Ja1_iv Jb1_iv jJa1 jJb1)
  have jG2 := ijadd _ _ (ijmul Jb0_iv Jb0_iv jJb0 jJb0) (ijmul Jb1_iv Jb1_iv jJb1 jJb1)
  have hd_val :=
    ((jG0.2.1.mul ((jG1.2.2.1.mul jG2.2.2.2).sub (jG1.2.2.2.mul jG2.2.2.1))).add
     (jG0.2.2.2.mul ((jG1.2.1.mul jG2.2.2.1).sub (jG1.2.2.1.mul jG2.2.1)))).sub
    (jG0.2.2.1.mul ((jG1.2.1.mul jG2.2.2.2).sub (jG1.2.2.2.mul jG2.2.1)))
  have hdet_eq : volume a b p =
      ((Z a b (Flows.gram a b) p 0 * (Z a b (first a b) p 1 * Z a b (second a b) p 2 -
          Z a b (second a b) p 1 * Z a b (first a b) p 2) +
        Z a b (second a b) p 0 * (Z a b (Flows.gram a b) p 1 * Z a b (first a b) p 2 -
          Z a b (first a b) p 1 * Z a b (Flows.gram a b) p 2)) -
       Z a b (first a b) p 0 * (Z a b (Flows.gram a b) p 1 * Z a b (second a b) p 2 -
          Z a b (second a b) p 1 * Z a b (Flows.gram a b) p 2)) := by
    simp only [volume, wedge, first, second, third, dot₃, cross_apply, Matrix.cons_val]; ring
  rw [hdet_eq, hf1_0 p, hf1_1 p, hf1_2 p, hf2_0 p, hf2_1 p, hf2_2 p, hf3_0 p, hf3_1 p, hf3_2 p]
  exact hd_val

theorem ball_cert {p : Point} (hp : p ∈ dom) :
    0 < tangent a b p 1 ∧ volume a b p < -1 := by
  have hdist : (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 3) ^ 2 + (p 2 - 1 / 4) ^ 2 < rad ^ 2 := hp.2
  have hrad_pos : 0 < rad := by norm_num [rad]
  have hx : 1 / 2 - rad ≤ p 0 ∧ p 0 ≤ 1 / 2 + rad := by
    have : |p 0 - 1 / 2| ≤ rad := le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (p 1 - 1 / 3), sq_nonneg (p 2 - 1 / 4)]) hrad_pos.le
    exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
  have hy : 1 / 3 - rad ≤ p 1 ∧ p 1 ≤ 1 / 3 + rad := by
    have : |p 1 - 1 / 3| ≤ rad := le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (p 0 - 1 / 2), sq_nonneg (p 2 - 1 / 4)]) hrad_pos.le
    exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
  have hz : 1 / 4 - rad ≤ p 2 ∧ p 2 ≤ 1 / 4 + rad := by
    have : |p 2 - 1 / 4| ≤ rad := le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (p 0 - 1 / 2), sq_nonneg (p 1 - 1 / 3)]) hrad_pos.le
    exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
  have he1 : In (E1 p) (16487, 16488) :=
    exp_taylor_in (lo := 1 / 2 - rad) (hi := 1 / 2 + rad)
      (by norm_num [rad]) (by norm_num [rad]) hx.1 hx.2
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
  have he2 : In (E2 p) (13956, 13957) :=
    exp_taylor_in (lo := 1 / 3 - rad) (hi := 1 / 3 + rad)
      (by norm_num [rad]) (by norm_num [rad]) hy.1 hy.2
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
  have he3 : In (E3 p) (12840, 12841) :=
    exp_taylor_in (lo := 1 / 4 - rad) (hi := 1 / 4 + rad)
      (by norm_num [rad]) (by norm_num [rad]) hz.1 hz.2
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
  have hf1 : In (F1 p) (27182, 27183) :=
    exp_taylor_in (lo := 2 * (1 / 2 - rad)) (hi := 2 * (1 / 2 + rad))
      (by norm_num [rad]) (by norm_num [rad]) (by linarith [hx.1]) (by linarith [hx.2])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
  have hf2 : In (F2 p) (19477, 19478) :=
    exp_taylor_in (lo := 2 * (1 / 3 - rad)) (hi := 2 * (1 / 3 + rad))
      (by norm_num [rad]) (by norm_num [rad]) (by linarith [hy.1]) (by linarith [hy.2])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
  have hS : In √5 (22360, 22361) := sqrt5_in
  have hS_tight : (2236067 / 1000000 : ℝ) ≤ √5 ∧ √5 ≤ (2236068 / 1000000 : ℝ) := by
    constructor
    · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hes_lo : (2236067 / 1000000 : ℝ) * (1 / 2 - rad) ≤ √5 * p 0 := by
    have h2 : (0 : ℝ) ≤ 1 / 2 - rad := by norm_num [rad]
    nlinarith [hS_tight.1, hx.1]
  have hes_hi : √5 * p 0 ≤ (2236068 / 1000000 : ℝ) * (1 / 2 + rad) := by
    have h2 : (0 : ℝ) ≤ √5 := by positivity
    nlinarith [hS_tight.2, hx.2]
  have hes : In (exp (√5 * p 0)) (30588, 30589) :=
    exp_taylor_in (lo := (2236067 / 1000000 : ℝ) * (1 / 2 - rad))
      (hi := (2236068 / 1000000 : ℝ) * (1 / 2 + rad))
      (by norm_num [rad]) (by norm_num [rad]) hes_lo hes_hi
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, rad, D, Nat.factorial])
  have hP : In (Pf p) (28902, 28907) := hes.mul (cos_in hy.1 hy.2)
  have hQ : In (Qf p) (10005, 10009) := hes.mul (sin_in hy.1 hy.2)
  obtain ⟨v1_r, det_r, hv1_eq, hdet_eq, hsound⟩ := along_det p
  obtain ⟨hv1, hdet⟩ := hsound he1 he2 he3 hf1 hf2 hP hQ hS
  obtain ⟨hc1, hc2⟩ := cert_eval
  have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hv1_pos : (0 : ℝ) < (evalIv (16487, 16488) (13956, 13957) (12840, 12841)
      (27182, 27183) (19477, 19478) (28902, 28907) (10005, 10009) (22360, 22361)).1.1 := by
    exact_mod_cast hc1
  have hdet_lt : ((evalIv (16487, 16488) (13956, 13957) (12840, 12841)
      (27182, 27183) (19477, 19478) (28902, 28907) (10005, 10009) (22360, 22361)).2.2 : ℝ) <
      -(D : ℝ) := by
    exact_mod_cast hc2
  refine ⟨?_, ?_⟩
  · rw [← hv1_eq]
    exact pos_of_mul_pos_right (lt_of_lt_of_le hv1_pos hv1.1) hD.le
  · rw [← hdet_eq]
    have hlt : (D : ℝ) * det_r < (D : ℝ) * (-1) := by linarith [hdet.2, hdet_lt]
    exact lt_of_mul_lt_mul_left hlt hD.le

private lemma eigen_a : Eigen a 1 := by
  constructor
  · unfold a; fun_prop
  · intro p
    rw [partials_a.trace (x := p) (r := E1 p) (s := E2 p) (t := E3 p)
      (by apply coordinate_of_deriv; simp [E1, Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [E2, Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [E3, Function.update]; compute_derivative)]
    unfold a E1 E2 E3; ring

private lemma eigen_b : Eigen b 4 := by
  constructor
  · unfold b; fun_prop
  · intro p
    rw [partials_b.trace (x := p) (r := 4 * F1 p + 5 * Pf p) (s := 4 * F2 p - Pf p) (t := 0)
      (by
        apply coordinate_of_deriv
        have := (((hasDerivAt_id' (p 0)).const_mul 2).exp.const_mul 2).add
          ((((hasDerivAt_id' (p 0)).const_mul √5).exp.const_mul (cos (p 1))).const_mul √5)
        simp only [bx, F1, Pf, Function.update]
        exact (this.congr_deriv (by
          have hsq : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
          linear_combination (cos (p 1) * exp (√5 * p 0)) * hsq)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp; ring))
      (by
        apply coordinate_of_deriv
        simp [byf, F2, Qf, Pf, Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)]
    unfold b F1 F2 Pf; ring

private lemma eigen_c : Eigen c 0 :=
  ⟨contDiff_const, fun p => by simp [c, laplacian, coordinate]⟩

theorem class_one :
    Triple dom a b c 1 4 0 ∧
    (∀ p ∈ dom, 0 < tangent a b p 1 ∧ volume a b p < -1) ∧
    (∀ p ∈ dom, arcRank a b dom p = 4 ∧ globalRank a b dom p = 4) ∧
    genericRank dom a b c = 4 ∧
    Belongs dom a b c .constant := by
  have hreg : ∀ p ∈ dom, regular a b p := fun p hp he => by
    have h1 := congrFun he 1; change tangent a b p 1 = 0 at h1; linarith [(ball_cert hp).1]
  have ht : Triple dom a b c 1 4 0 :=
    ⟨by norm_num, eigen_a.onSet dom, eigen_b.onSet dom, eigen_c.onSet dom, fun p hp =>
      plane_of_regular (hreg p hp) (r := 0) (s := 0) (by funext i; simp [c, gradient, coordinate])⟩
  have hga : AnalyticOnNhd ℝ a dom := fun q _ =>
    ((anaCoord analyticAt_id 0).rexp.add (anaCoord analyticAt_id 1).rexp).add
      (anaCoord analyticAt_id 2).rexp
  have hgb : AnalyticOnNhd ℝ b dom := fun q _ =>
    ((analyticAt_const.mul (anaCoord analyticAt_id 0)).rexp.add
      (analyticAt_const.mul (anaCoord analyticAt_id 1)).rexp).add
      ((analyticAt_const.mul (anaCoord analyticAt_id 0)).rexp.mul
        (Real.analyticAt_cos.comp (f := fun x : Point => x 1) (anaCoord analyticAt_id 1)))
  have hrk : ∀ p ∈ dom, arcRank a b dom p = 4 ∧ globalRank a b dom p = 4 := by
    intro p hp
    have hvol : volume a b p ≠ 0 := by linarith [(ball_cert hp).2]
    have h4 : arcRank a b dom p = 4 :=
      four_of_volume (open_ball p0 rad) hga hgb
        (mem_connectedComponentIn (self_mem_fibre hp a b)) hvol
    have hle : globalRank a b dom p ≤ 4 := rankOn_le_four a b (fibre a b dom p)
    have := arcRank_le_globalRank a b dom p
    omega
  have hp0 : p0 ∈ dom := mem_ball (by norm_num [rad])
  have hgen : genericRank dom a b c = 4 :=
    fixed_rank ht (open_ball p0 rad) (preconnected_ball p0 rad) ⟨p0, hp0, hreg p0 hp0⟩
      fun p hp => (hrk p hp).1
  exact ⟨ht, fun p hp => ball_cert hp, hrk, hgen, Or.inr (Or.inr ⟨1, fun _ _ => rfl⟩)⟩

end ClassOne

end Heat.Helmholtz.Witness
