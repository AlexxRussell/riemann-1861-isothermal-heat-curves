module

public import Heat.Helmholtz.LineReal

@[expose] public section

/-! Contraction of the prolonged determinant equations in a real contact direction. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p u v t : Point} {n : ℕ} {ι : Type*}
  {H A : ι → germs p}

def shift (t : Point) (H : ι → germs p) (i : ι) := diff t (H i)

structure Layer (n : ℕ) (H : ι → germs p) : Prop where
  harmonic : ∀ i, TraceFree n (H i)
  van : ∀ i, H i ∈ vanish p n

lemma Layer.next (h : Layer (n+1) H) (t : Point) : Layer n (shift t H) :=
  ⟨fun i => (h.harmonic i).diff _,fun i => lower (h.van i) _⟩

lemma Layer.data (h : Layer n H) (ht : ∀ i, shift t H i ∈ vanish p n) :
    Data t n H := ⟨h.harmonic,h.van,ht⟩

lemma shift_expand (t : Point) (H : ι → germs p) : shift t (expand H) = expand (shift t H) :=
  funext fun i => comm t (axis i.2) _

variable [Fintype ι]

lemma diff_sum (t : Point) (H : ι → germs p) : diff t (∑ i, H i) = ∑ i, diff t (H i) := by
  let L : germs p →+ germs p := ⟨⟨diff t,diff_zero t⟩,diff_add t⟩
  exact map_sum L H _

lemma shift_terms (t : Point) (A H : ι → germs p) :
    diff t (terms A H) = terms (shift t A) H + terms A (shift t H) := by
  simp only [terms,shift,diff_sum,diff_mul,Finset.sum_add_distrib]

lemma shift_order (t : Point) (hh : ∀ i, H i ∈ vanish p n)
    (ht : terms A H ∈ vanish p (n+1)) : terms A (shift t H) ∈ vanish p n := by
  have hs := lower ht t
  rw [shift_terms] at hs
  simpa only [add_sub_cancel_left] using (vanish p n).sub_mem hs (terms_order (shift t A) hh)

variable {M : ι × Fin 3 → germs p}

lemma shift_zero (t : Point) (hh : ∀ i, H i ∈ vanish p (n+1))
    (ht : E₀ M H ∈ vanish p (n+1)) : E₀ M (shift t H) ∈ vanish p n := by
  simpa only [E₀,shift_expand] using shift_order t (expand_order hh) ht

lemma shift_one (t : Point) (hh : ∀ i, H i ∈ vanish p (n+2))
    (ht : E₁ M H ∈ vanish p (n+1)) : E₁ M (shift t H) ∈ vanish p n := by
  simpa only [E₁,shift_expand] using shift_order t (expand_order (expand_order hh)) ht

lemma shift_two (t : Point) (hh : ∀ i, H i ∈ vanish p (n+3))
    (ht : E₂ M H ∈ vanish p (n+1)) : E₂ M (shift t H) ∈ vanish p n := by
  simpa only [E₂,shift_expand] using shift_order t (expand_order (expand_order (expand_order hh))) ht

end Heat.Helmholtz.Line
