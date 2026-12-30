module

public import Heat.Helmholtz.UmbilicUnique

@[expose] public section

/-! The seven-row tests at degree twenty-six already decide every higher degree. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {G : Fin 3 → germs p} {d : ℕ} {W : Row} {L : Dual}

abbrev Slots (d : ℕ) := Fin 3 × Fin (d+1)

def entry (W : Row) (s : Slots d) := (W s.1).coeff s.2
def mon (s : Slots d) := atom s.1 s.2

lemma reconstruction (h : Bounded d W) :
    W = ∑ s : Slots d, entry W s • mon s := by
  funext i
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply,Pi.smul_apply,entry,mon,atom,smul_eq_C_mul,mul_ite,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun n => C ((W i).coeff n) * X^n)]
    exact (W i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (h i))
  · intro j _ hj
    simp [Ne.symm hj]
  simp

lemma read_dual (h : Bounded d W) (L : Dual) :
    L W = ∑ s : Slots d, entry W s * L (mon s) := by
  conv_lhs => rw [reconstruction h,map_sum]
  simp only [map_smul,smul_eq_mul]

lemma entry_mon (s t : Slots d) : entry (mon s) t = if s = t then (1:ℂ) else 0 := by
  by_cases h : t.1 = s.1
  · simp [entry,mon,atom,h,coeff_X_pow,Prod.ext_iff,← Fin.ext_iff,eq_comm]
  have he : s ≠ t := fun hz => h (congrArg Prod.fst hz.symm)
  simp [entry,mon,atom,h,he]

def extendDual (P : RingC) (L : Dual) : Dual where
  toFun W := L (P • W)
  map_add' := by intro X Y; rw [smul_add,map_add]
  map_smul' := by intro c W; rw [smul_comm P c,map_smul]; rfl

lemma extend_tests (h : Tests d (Conic.roots G) L) (n : ℕ) (hn : n+26 ≤ 2*d) :
    Tests 13 (Conic.roots G) (extendDual (X^n) L) := by
  intro k hk P hp
  change L ((X^n : RingC) • P • Conic.roots G k) = 0
  rw [smul_smul]
  apply h k hk
  have he := natDegree_mul_le (p := (X^n : RingC)) (q := P)
  rw [natDegree_X_pow] at he
  omega

lemma mon_mul (i : Fin 3) (k n : ℕ) : (X^k : RingC) • atom i n = atom i (k+n) := by
  funext j
  simp [atom,mul_ite,pow_add]

theorem decisive_finite (h : ∀ L, Tests 13 (Conic.roots G) L →
    ∀ s : Slots 26, L (mon s) = 0) : Decisive G := by
  intro d L hd ht W hw
  rw [read_dual hw]
  apply Finset.sum_eq_zero
  intro s _
  have hi : s.2.val ≤ 2*d := Nat.lt_succ_iff.mp s.2.isLt
  let q := min s.2.val 26
  let n := s.2.val-q
  have hq : q < 26+1 := by unfold q; omega
  have hn : n+26 ≤ 2*d := by unfold n q; omega
  have hs := h _ (extend_tests ht n hn) (s.1,⟨q,hq⟩)
  change L ((X^n : RingC) • atom s.1 q) = 0 at hs
  rw [mon_mul,show n+q = s.2.val from by unfold n q; omega] at hs
  exact mul_eq_zero_of_right _ hs

end Heat.Helmholtz.Conic
