module

public import Heat.Weighted.Rank

@[expose] public section

/-! A four-mode counterexample to both of Zaremba's alternatives.
The first obstruction allows any continuous scalar label and an arbitrary
residual profile. The second allows all separated products and even a
free stationary term. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {B : Set Point} {I : Set ℝ} {n : ℕ} {p q : Point} {μ : ℝ}

lemma labels_of_shape (hp : p ∈ upper) (hq : q ∈ upper) {i j : Fin n}
    (hij : i ≠ j) (hi : shape i p = shape i q) (hj : shape j p = shape j q) :
    H p = H q ∧ s p = s q := by
  have he : shape i p * shape j q = shape j p * shape i q := by rw [hi,hj,mul_comm]
  have hx : exp (freq i*s p + freq j*s q) = exp (freq j*s p + freq i*s q) := by
    apply mul_left_cancel₀ (mul_ne_zero (H_pos hp).ne' (H_pos hq).ne')
    rw [exp_add,exp_add]
    unfold shape at he
    linear_combination he
  have hy := exp_injective hx
  have hz : (freq i-freq j)*(s p-s q) = 0 := by linear_combination hy
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (freq_inj.ne hij)))
  refine ⟨?_,hs⟩
  unfold shape at hi
  rw [hs] at hi
  exact mul_right_cancel₀ (exp_ne_zero _) hi

lemma two_survive (hn : 3 ≤ n) (μ : ℝ) :
    ∃ i j : Fin n, i ≠ j ∧ rate i ≠ μ ∧ rate j ≠ μ := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hbc : b ≠ c := by simp [b,c]
  have hac : a ≠ c := by simp [a,c]
  by_cases ha : rate a = μ
  · exact ⟨b,c,hbc,ha ▸ rate_inj.ne hab.symm,ha ▸ rate_inj.ne hac.symm⟩
  by_cases hb : rate b = μ
  · exact ⟨a,c,hac,ha,hb ▸ rate_inj.ne hbc.symm⟩
  exact ⟨a,b,hab,ha,hb⟩

theorem no_envelope (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hto : IsOpen I) (ht : I.Nonempty) (hm : 3 ≤ n)
    {α β : Scalar} {g : ℝ → ℝ → ℝ} (hβ : ContinuousOn β B)
    (h : ∀ t ∈ I, ∀ x ∈ B, signal n t x = α x * exp (μ*t) + g t (β x)) : False := by
  apply no_single_label ho hn hB hβ
  intro x hx y hy e
  have he (t : ℝ) (ht' : t ∈ I) :
      ∑ i : Fin n, (shape i x - shape i y) * exp (rate i*t) =
        (α x-α y) * exp (μ*t) := by
    simp only [sub_mul,Finset.sum_sub_distrib,← signal_eq,h _ ht' _ hx,h _ ht' _ hy,e]
    ring
  obtain ⟨i,j,hij,hi,hj⟩ := two_survive hm μ
  exact labels_of_shape (hB hx) (hB hy) hij
    (sub_eq_zero.mp (exp_unique_ne hto ht he i hi))
    (sub_eq_zero.mp (exp_unique_ne hto ht he j hj))

def ParallelEnvelope (u : ℝ → Scalar) (B : Set Point) (I : Set ℝ) : Prop :=
  ∃ (α β : Scalar) (μ : ℝ) (g : ℝ → ℝ → ℝ), ContinuousOn β B ∧
    ∀ t ∈ I, ∀ x ∈ B, u t x = α x * exp (μ*t) + g t (β x)

def ThreeProducts (u : ℝ → Scalar) (B : Set Point) (I : Set ℝ) : Prop :=
  ∃ (v : Scalar) (f : Fin 3 → Scalar) (g : Fin 3 → ℝ → ℝ),
    ∀ t ∈ I, ∀ x ∈ B, u t x = v x + ∑ i, g i t * f i x

theorem signal_spans (hp : p ∈ upper) (hto : IsOpen I) (ht : I.Nonempty) (hm : 2 ≤ n) :
    Spanning (signal n) I p := by
  apply (spanning_iff hp (fun t _ => (packet_smooth (fun _ : Fin n => 1) t).contDiffAt)).mpr
  exact packet_spans hto ht (i := ⟨0,by omega⟩) (j := ⟨1,by omega⟩)
    (by simp) one_ne_zero one_ne_zero _

theorem counterexample (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hto : IsOpen I) (ht : I.Nonempty) :
    (∀ x ∈ B, regular H Q x ∧ laplacian H x = 0 ∧ laplacian Q x = 0 ∧
      arcRank H Q B x = 3 ∧ globalRank H Q B x = 3) ∧
    CaloricOn B I (signal 4) ∧
    (∀ t ∈ I, basicOnArcs H Q B (signal 4 t)) ∧
    (∀ x ∈ B, Spanning (signal 4) I x) ∧
    ¬ ParallelEnvelope (signal 4) B I ∧ ¬ ThreeProducts (signal 4) B I := by
  refine ⟨fun x hx => ⟨regular_HQ (hB hx),harmonic_H (hB hx),harmonic_Q (hB hx),
    rank_three ho hB hx⟩,caloric hB (packet_heat _) 0,
    fun t _ => basic_heat hB _ t 0,fun x hx => signal_spans (hB hx) hto ht (by decide),?_,?_⟩
  · rintro ⟨α,β,μ,g,hβ,h⟩
    exact no_envelope ho hn hB hto ht (by decide : 3 ≤ 4) hβ h
  · rintro ⟨v,f,g,h⟩
    exact (by decide : ¬4 ≤ 3) (separated_bound ho hn hB hto ht h)

theorem constant_profile :
    OneDim (fun _ _ => 1) (s '' B) I ∧
    ∀ x ∈ upper, ¬ Spanning (heat (fun _ _ => 1) 0) I x := by
  refine ⟨⟨fun _ _ _ _ => contDiffAt_const,?_⟩,?_⟩
  · intro t _ z _
    simpa using hasDerivAt_const t (1:ℝ)
  · intro x hx
    rw [spanning_iff hx (fun _ _ => contDiffAt_const)]
    simp [JetSpans]

end Heat.Weighted
