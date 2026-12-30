module

public import Heat.Weighted.Gaussian

@[expose] public section

/-! Distinct Gaussian snapshots are independent on every nonempty
open spatial domain. In particular there is no finite separation rank. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {B : Set Point} {p : Point} {I : Set ℝ} {n : ℕ}

lemma exists_nonzero_s (ho : IsOpen B) (hn : B.Nonempty) :
    ∃ p ∈ B, s p ≠ 0 := by
  obtain ⟨x,hx⟩ := hn
  by_cases h : s x = 0
  · obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (near_vertical ho hx)
    obtain ⟨z,hz,hz'⟩ := exists_between hab.2
    exact ⟨vertical x z,hsub ⟨hab.1.trans hz,hz'⟩,by rw [s_vertical,← h]; exact hz.ne'⟩
  exact ⟨x,hx,h⟩

lemma squares_near (ho : IsOpen B) (hp : p ∈ B) (hs : s p ≠ 0) :
    ∀ᶠ z in 𝓝 (s p^2), ∃ x ∈ B, H x = H p ∧ s x^2 = z := by
  let g := fun z : ℝ => if s p < 0 then -√z else √z
  have hg : Continuous g := by
    unfold g
    split_ifs <;> fun_prop
  have he : g (s p^2) = s p := by
    unfold g
    rw [sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hs with h|h
    · simp [h,abs_of_neg h]
    · simp [h.not_gt,abs_of_pos h]
  have ht : Tendsto g (𝓝 (s p^2)) (𝓝 (s p)) := by
    have ht' := (hg.continuousAt (x := s p^2)).tendsto
    rw [he] at ht'
    exact ht'
  filter_upwards [ht.eventually (near_vertical ho hp),lt_mem_nhds (sq_pos_of_ne_zero hs)]
    with z hz hz'
  refine ⟨vertical p (g z),hz,rfl,?_⟩
  rw [s_vertical]
  unfold g
  split_ifs <;> simp only [neg_sq,sq_sqrt (le_of_lt hz')]

def decay (t : ℝ) := -1/(8*t)

lemma decay_inj {T : Fin n → ℝ} (ht : ∀ i, 0 < T i) (he : Function.Injective T) :
    Function.Injective (decay ∘ T) := by
  intro i j h
  apply he
  change -1/(8*T i) = -1/(8*T j) at h
  have hi := ht i
  have hj := ht j
  field_simp at h
  linarith

theorem pulse_independent (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    {T : Fin n → ℝ} (ht : ∀ i, 0 < T i) (he : Function.Injective T) :
    LinearIndependent ℝ (snapshots B pulse ∘ T) := by
  obtain ⟨p,hp,hs⟩ := exists_nonzero_s ho hn
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  let c := fun j => b j * H p / √(T j)
  have heq : ∀ᶠ z in 𝓝 (s p^2), ∑ j, c j * exp ((decay ∘ T) j*z) = 0 := by
    filter_upwards [squares_near ho hp hs] with z hz
    obtain ⟨x,hx,hH,hz⟩ := hz
    have h := congrFun hb (⟨x,hx⟩ : B)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,
      Function.comp_apply,snapshots,pulse,heat,gaussian,hH,hz,add_zero] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    rw [Function.comp_apply,decay,show -1/(8*T j)*z = -z/(8*T j) by ring]
    unfold c
    ring
  have hz := exp_unique Finset.univ _ c (decay_inj ht he) heq i (Finset.mem_univ i)
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (sqrt_pos.mpr (ht i)).ne')).resolve_right
    (H_pos (hB hp)).ne'

theorem pulse_infinite (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hi : IsOpen I) (hi' : I.Nonempty) (ht : I ⊆ Ioi (0:ℝ))
    (W : Submodule ℝ (B → ℝ)) [Module.Finite ℝ W] :
    ∃ t ∈ I, snapshots B pulse t ∉ W := by
  classical
  obtain ⟨t,ht'⟩ := hi'
  have hinf := infinite_of_mem_nhds t (hi.mem_nhds ht')
  let E : ℕ ↪ I := hinf.natEmbedding I
  let m := Module.finrank ℝ W + 1
  let T (j : Fin m) := (E j.val).val
  have hm (j) : T j ∈ I := (E j.val).property
  have he : Function.Injective T := fun _ _ h => Fin.ext (E.injective (Subtype.ext h))
  have hlin := pulse_independent ho hn hB (fun j => ht (hm j)) he
  by_contra! h
  have hsub : Submodule.span ℝ (range (snapshots B pulse ∘ T)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact h _ (hm j)
  have hd := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hlin,Fintype.card_fin] at hd
  exact (Nat.not_succ_le_self _) hd

theorem pulse_no_products (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hi : IsOpen I) (hi' : I.Nonempty) (ht : I ⊆ Ioi (0:ℝ))
    {u : Scalar} {f : Fin n → Scalar} {g : Fin n → ℝ → ℝ}
    (h : ∀ t ∈ I, ∀ x ∈ B, pulse t x = u x + ∑ j, g j t * f j x) : False := by
  let w (i : Option (Fin n)) := fun x : B => (i.elim u f) x.val
  let W := Submodule.span ℝ (range w)
  have : Module.Finite ℝ W := Module.Finite.span_of_finite _ (Set.finite_range w)
  obtain ⟨t,ht',hno⟩ := pulse_infinite ho hn hB hi hi' ht W
  apply hno
  have he : snapshots B pulse t = w none + ∑ j, g j t • w (some j) := by
    funext x
    simp only [snapshots,h _ ht' _ x.property,Pi.add_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,w]
    rfl
  rw [he]
  exact Submodule.add_mem _ (Submodule.subset_span (mem_range_self _))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self _)))

end Heat.Weighted
