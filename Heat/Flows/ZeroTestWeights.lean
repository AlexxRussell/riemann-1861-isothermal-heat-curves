module

public import Heat.Flows.ZeroTestPole

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace ZeroTest
open MeasureTheory
open scoped ENNReal ContDiff

variable {B D : Set Point} {p : Point} {r : ℝ} {T : Scalar}

variable {K : ℕ → Set Point} {c : ℕ → Scalar} {m j : ℕ}

structure Exhaustion (B : Set Point) (K : ℕ → Set Point) : Prop where
  compact : ∀ j, IsCompact (K j)
  convex : ∀ j, Convex ℝ (K j)
  inside : ∀ j, K j ⊆ B
  mono : Monotone K
  cover : ∀ p ∈ B, ∃ j, p ∈ interior (K j)

def smooth (B : Set Point) (c : ℕ → Scalar) :=
  ∀ j, ∀ x ∈ B, ContDiffAt ℝ 1 (c j) x

def normOne (f : Scalar) (D : Set Point) : ℝ :=
  sSup ((fun x => max ‖f x‖ ‖fderiv ℝ f x‖) '' D)

def weight (K : ℕ → Set Point) (c : ℕ → Scalar) (j : ℕ) : ℝ :=
  (1/2)^j / (1 + normOne (c j) (K j)^2)

def term (K : ℕ → Set Point) (c : ℕ → Scalar) (j : ℕ) : Scalar :=
  fun x => weight K c j * (c j x)^2

def total (K : ℕ → Set Point) (c : ℕ → Scalar) : Scalar := fun x => ∑' j, term K c j x

lemma weight_pos (K : ℕ → Set Point) (c : ℕ → Scalar) (j : ℕ) :
    0 < weight K c j := by unfold weight; positivity

lemma term_nonneg (K : ℕ → Set Point) (c : ℕ → Scalar) (j : ℕ) (x : Point) :
    0 ≤ term K c j x := mul_nonneg (weight_pos _ _ _).le (sq_nonneg _)

lemma norm_bound (h : Exhaustion B K) (hc : smooth B c) (j : ℕ) (hp : p ∈ K m) :
    ‖c j p‖ ≤ normOne (c j) (K m) ∧ ‖fderiv ℝ (c j) p‖ ≤ normOne (c j) (K m) := by
  have hh : ContinuousOn (fun x => max ‖c j x‖ ‖fderiv ℝ (c j) x‖) (K m) := by
    intro x hx
    have hd := hc j x (h.inside _ hx)
    apply ContinuousAt.continuousWithinAt
    exact hd.continuousAt.norm.max (hd.continuousAt_fderiv (by decide)).norm
  exact max_le_iff.mp (le_csSup ((h.compact m).bddAbove_image hh) (mem_image_of_mem _ hp))

/-- On K_m take the larger set K_(max m j) to control the finitely
many initial terms. The tail is bounded by the geometric series. -/
def bound (K : ℕ → Set Point) (c : ℕ → Scalar) (m j : ℕ) :=
  weight K c j * normOne (c j) (K (max m j))^2

lemma summable_bound (K : ℕ → Set Point) (c : ℕ → Scalar) (m : ℕ) :
    Summable (bound K c m) := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← summable_nat_add_iff m]
  apply Summable.of_nonneg_of_le _ _ ((summable_nat_add_iff m).mpr hs)
  · exact fun j => mul_nonneg (weight_pos _ _ _).le (sq_nonneg _)
  intro j
  simp only [bound,max_eq_right (Nat.le_add_left m j),weight]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [show 0 < (1/2:ℝ)^(j+m) by positivity]

lemma term_bound (h : Exhaustion B K) (hc : smooth B c) (j : ℕ) (hp : p ∈ K m) :
    ‖term K c j p‖ ≤ bound K c m j := by
  rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos K c j).le
  have hh := (norm_bound h hc j (h.mono (le_max_left m j) hp)).1
  simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hh 2


lemma sum_at (h : Exhaustion B K) (hc : smooth B c) (hp : p ∈ K m) :
    Summable (fun j => term K c j p) :=
  Summable.of_norm_bounded (summable_bound K c m) (fun j => term_bound h hc j hp)

theorem total_cont (h : Exhaustion B K) (hc : smooth B c) (m : ℕ) :
    ContinuousOn (total K c) (K m) := by
  apply continuousOn_tsum _ (summable_bound K c m) (fun j _ hp => term_bound h hc j hp)
  intro j x hx
  exact (continuousAt_const.mul ((hc j x (h.inside m hx)).continuousAt.pow 2)).continuousWithinAt

lemma total_pos (h : Exhaustion B K) (hc : smooth B c) (hp : p ∈ K m)
    (hn : ∃ j, c j p ≠ 0) : 0 < total K c p := by
  obtain ⟨j,hj⟩ := hn
  exact lt_of_lt_of_le (mul_pos (weight_pos K c j) (sq_pos_of_ne_zero hj))
    ((sum_at h hc hp).le_tsum j (fun i _ => term_nonneg _ _ i p))

lemma common_bound (h : Exhaustion B K) (hc : smooth B c)
    (hp : p ∈ K m) (hz : ∀ j, c j p = 0) {y : Point} (hy : y ∈ K m) (j : ℕ) :
    term K c j y ≤ bound K c m j * ‖y-p‖^2 := by
  have hb (x : Point) (hx : x ∈ K m) : ‖fderiv ℝ (c j) x‖ ≤ normOne (c j) (K (max m j)) :=
    (norm_bound h hc j (h.mono (le_max_left m j) hx)).2
  have hd := (h.convex m).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hc j x (h.inside m hx)).differentiableAt (by decide)) hb hp hy
  rw [hz j,sub_zero] at hd
  unfold term bound
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (weight_pos K c j).le
  simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hd 2


theorem criterion (h : Exhaustion B K) (hc : smooth B c) :
    (∀ p ∈ B, ∃ j, c j p ≠ 0) ↔
    ∀ m, (∫⁻ x in K m, density (total K c) x) < ⊤ := by
  constructor
  · intro hn m
    exact finite (h.compact m) (total_cont h hc m)
      (fun x hx => total_pos h hc hx (hn x (h.inside m hx)))
  intro hv p hp
  by_contra! hz
  obtain ⟨m,hm⟩ := h.cover _ hp
  let M := ∑' j, bound K c m j
  have hM : 0 ≤ M := tsum_nonneg (fun _ => mul_nonneg (weight_pos _ _ _).le (sq_nonneg _))
  have hc' : 0 < √(M+1) := by positivity
  apply (hv m).ne
  apply diverges (h.compact m).measurableSet hm hc'
  intro y hy
  apply (sqrt_le_left (by positivity)).mpr
  rw [mul_pow,sq_sqrt (by positivity)]
  have HH := (sum_at h hc hy).tsum_le_tsum (common_bound h hc (interior_subset hm) hz hy)
    ((summable_bound K c m).mul_right (‖y-p‖^2))
  rw [tsum_mul_right] at HH
  exact HH.trans (mul_le_mul_of_nonneg_right (by change M ≤ M + 1; linarith) (sq_nonneg _))

end ZeroTest
end Heat.Flows
