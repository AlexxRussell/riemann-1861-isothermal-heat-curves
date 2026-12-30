module

public import Heat.Helmholtz.LineStep

@[expose] public section

/-! The Helmholtz product identity and its first prolongation. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p : Point} {f g : germs p} {m n : ℕ} {ι : Type*}

lemma lap_add (f g : germs p) : lap (f+g) = lap f + lap g := by
  simp only [lap,diff_add]
  ring

lemma lap_sum [Fintype ι] (F : ι → germs p) :
    lap (∑ i, F i) = ∑ i, lap (F i) := by
  let L : germs p →+ germs p := ⟨⟨lap,by simp [lap]⟩,lap_add⟩
  exact map_sum L F _

lemma lap_order (hf : f ∈ vanish p (n+2)) : lap f ∈ vanish p n :=
  (vanish p n).add_mem ((vanish p n).add_mem (lower (lower hf _) _) (lower (lower hf _) _))
    (lower (lower hf _) _)

lemma halve (hf : f+f ∈ vanish p n) : f ∈ vanish p n := by
  have h : const p (1/2) * (f+f) = f := by
    rw [← two_mul,← mul_assoc,← map_ofNat (const p) 2,← map_mul]
    norm_num
  exact h ▸ (vanish p n).mul_mem_left (const p (1/2)) hf

def expand (A : ι → germs p) (i : ι × Fin 3) := diff (axis i.2) (A i.1)
def pull (μ : ι → ℝ) (i : ι × Fin 3) := μ i.1
def evolve (μ : ι → ℝ) (A : ι → germs p) (i : ι) := lap (A i) + const p (μ i)*A i

variable [Fintype ι]

def terms (A H : ι → germs p) := ∑ i, A i * H i

variable {A H : ι → germs p} {μ : ι → ℝ}

lemma lap_terms (he : ∀ i, Eigen (μ i) (H i)) (A : ι → germs p) :
    lap (terms A H) = terms (evolve μ A) H +
      (terms (expand A) (expand H) + terms (expand A) (expand H)) := by
  simp only [terms,lap_sum,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : lap (H i) = _ := he i
  simp only [Fin.sum_univ_three,expand,evolve,lap,diff_mul,diff_add] at hi ⊢
  linear_combination A i * hi

lemma terms_order (A : ι → germs p) (hh : ∀ i, H i ∈ vanish p n) :
    terms A H ∈ vanish p n :=
  (vanish p n).sum_mem (fun i _ => (vanish p n).mul_mem_left _ (hh i))

omit [Fintype ι] in
lemma expand_order (hh : ∀ i, H i ∈ vanish p (n+1)) :
    ∀ i, expand H i ∈ vanish p n :=
  fun _ => lower (hh _) _

omit [Fintype ι] in
lemma expand_eigen (he : ∀ i, Eigen (μ i) (H i)) : ∀ i, Eigen (pull μ i) (expand H i) :=
  fun _ => (he _).diff _

lemma extract (he : ∀ i, Eigen (μ i) (H i)) (hh : ∀ i, H i ∈ vanish p n)
    (ht : lap (terms A H) ∈ vanish p n) : terms (expand A) (expand H) ∈ vanish p n := by
  rw [lap_terms he] at ht
  apply halve
  simpa only [add_sub_cancel_left] using (vanish p n).sub_mem ht (terms_order (evolve μ A) hh)

theorem prolong_terms (he : ∀ i, Eigen (μ i) (H i)) (hh : ∀ i, H i ∈ vanish p (n+2))
    (ht : terms A H ∈ vanish p (n+5)) :
    terms (expand A) (expand H) ∈ vanish p (n+2) ∧
    terms (expand (expand A)) (expand (expand H)) ∈ vanish p (n+1) := by
  have hl := lap_order ht
  refine ⟨extract he hh (down hl),extract (expand_eigen he) (expand_order hh) ?_⟩
  have hd := lap_order hl
  rw [lap_terms he,lap_add,lap_add,lap_terms he] at hd
  have hp := terms_order (expand (evolve μ A)) (expand_order hh)
  have hs := (vanish p _).add_mem (terms_order (evolve μ (evolve μ A)) (fun i => down (hh i)))
    ((vanish p _).add_mem hp hp)
  apply halve
  simpa only [add_sub_cancel_left] using (vanish p _).sub_mem hd hs

end Heat.Helmholtz.Line
