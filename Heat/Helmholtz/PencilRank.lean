module

public import Heat.Helmholtz.PencilUniqueness

@[expose] public section

/-! Any five solutions at one eigenvalue are linearly dependent over
the reals, with the same relation throughout a neighbourhood. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Order

open Bivariate


variable {p : Labels} {s : System p} {f g : germs p}

lemma Solution.add (hf : Solution s f) (hg : Solution s g) : Solution s (f+g) := by
  constructor
  · simp only [X,Y,diff_add]
    linear_combination hf.left + hg.left
  simp only [X,Y,diff_add]
  linear_combination hf.right + hg.right

lemma Solution.scale (hf : Solution s f) (r : ℝ) : Solution s (scalar p r*f) := by
  constructor
  · simp only [X,Y,diff_mul,diff_scalar,zero_mul,zero_add]
    linear_combination scalar p r * hf.left
  simp only [X,Y,diff_mul,diff_scalar,zero_mul,zero_add]
  linear_combination scalar p r * hf.right

lemma datum_add (s : System p) (f g : germs p) : datum s (f+g) = datum s f + datum s g := by
  funext i
  fin_cases i <;> simp [datum,X,Y,mul_add]
  ring

lemma datum_scale (s : System p) (f : germs p) (r : ℝ) :
    datum s (scalar p r*f) = r • datum s f := by
  funext i
  fin_cases i <;> simp [datum,X,Y]
  ring

lemma combination (s : System p) {m : ℕ} (f : Fin m → germs p) (r : Fin m → ℝ)
    (hf : ∀ i, Solution s (f i)) (t : Finset (Fin m)) :
    Solution s (∑ i ∈ t, scalar p (r i)*f i) ∧
    datum s (∑ i ∈ t, scalar p (r i)*f i) = ∑ i ∈ t, r i • datum s (f i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨⟨by simp [X,Y],by simp [Y,X]⟩,?_⟩
    funext i
    fin_cases i <;> simp [datum,X,Y]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,datum_add,datum_scale,ih.2]
    exact ⟨((hf i).scale (r i)).add ih.1,rfl⟩

theorem dependent (s : System p) (hu : evaluate p s.res ≠ 0)
    (f : Fin 5 → germs p) (hf : ∀ i, Solution s (f i)) :
    ∃ r : Fin 5 → ℝ, (∃ i, r i ≠ 0) ∧ (∑ i, scalar p (r i)*f i) = 0 := by
  have hn : ¬ LinearIndependent ℝ (fun i => datum s (f i)) := by
    intro hh
    have he := hh.fintype_card_le_finrank
    simp at he
  obtain ⟨r,hr,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨hs,hd⟩ := combination s f r hf Finset.univ
  exact ⟨r,hi,hs.zero_datum hu (hd.trans hr)⟩

lemma coe_sum {m : ℕ} (F : Fin m → Labels → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (F i) p) (r : Fin m → ℝ) (t : Finset (Fin m)) :
    (∑ i ∈ t, scalar p (r i)*atPoint (ha i) : germs p).val =
      ((fun q => ∑ i ∈ t, r i*F i q) : Germ (𝓝 p) ℝ) := by
  induction t using Finset.induction_on with
  | empty => simp; rfl
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi,Subring.coe_add,ih]
    rfl

end Order

end Heat.Helmholtz.Fiber
