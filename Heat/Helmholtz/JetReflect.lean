module

public import Heat.Helmholtz.JetAlternative

@[expose] public section

/-! Real symbols on the null cone have conjugate projective roots. A finite representative always lies in the closed unit disk. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point} {z t : Option ℂ} {k : ℂ} {ι : Type*} {n : ℕ}

def Reflected (z t : Option ℂ) (k : ℂ) :=
  ∀ i, direction t i = k * star (direction z i)

def antipode (z : ℂ) := -1 / star z

lemma antipodal {z : ℂ} (hz : z ≠ 0) :
    Reflected (some z) (some (antipode z)) (-1 / (star z)^2) := by
  intro i
  have hh : starRingEnd ℂ z ≠ 0 := by simpa using hz
  rw [direction_some,direction_some]
  fin_cases i <;> simp [antipode] <;> field_simp <;> ring

lemma polar : Reflected none (some 0) (-1) := by
  intro i
  rw [direction_none,direction_some]
  fin_cases i <;> simp <;> ring

def Scales (q : ι → RingC) (n : ℕ) (z t : Option ℂ) (k : ℂ) :=
  ∀ i, spot t n (q i) = k * star (spot z n (q i))

lemma Reflected.next {q : ι → RingC} {a : ℂ} (h : Reflected z t k)
    (hb : Bounded n q) (hs : Scales q n z t a) : Scales (extend q) (n+2) z t (k*a) := by
  rintro ⟨i,j⟩
  rw [extend,show n+2 = 2+n by omega,spot_mul t (coord_degree j) (hb i),
    spot_mul z (coord_degree j) (hb i),hs i,star_mul]
  change direction t j * _ = _ * (_ * star (direction z j))
  rw [h j]
  ring

lemma scales_symbol [Fintype ι] {q : ι → RingC}
    (hs : Scales q n z t k) (U : ι → germs p) :
    spot t n (restrictSymbol q U) = k * star (spot z n (restrictSymbol q U)) := by
  simp only [restrictSymbol,←smul_eq_C_mul,map_sum,map_smul,smul_eq_mul,star_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i,star_mul]
  simp only [ev,Complex.star_def,Complex.conj_ofReal]
  ring

lemma Reflected.P (h : Reflected z t k) (η : ℝ) (C : Fin 3 → germs p) :
    spot t 4 (P η C) = k^2 * star (spot z 4 (P η C)) := by
  rw [sq]
  exact scales_symbol (h.next (n := 2) coord_degree h) _

lemma Reflected.R (h : Reflected z t k) (η : ℝ) (C : Fin 3 → germs p) :
    spot t 6 (R η C) = k^3 * star (spot z 6 (R η C)) := by
  rw [pow_succ',sq]
  exact scales_symbol (h.next (extend_degree (m := 2) coord_degree)
    (h.next (n := 2) coord_degree h)) _

end Heat.Helmholtz.ScalarJet
