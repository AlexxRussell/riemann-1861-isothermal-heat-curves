module

public import Heat.Helmholtz.ConicRows

@[expose] public section

/-! Pairing the principal rows with high-order homogeneous jets. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


universe u
variable {p : Point} {n k : ℕ} {ι : Type u}
  {H A : ι → germs p} {P : RingC} {R : ι × Fin 3 → RingC}

lemma more (h : Layer (n+1) H) : Layer n (expand H) :=
  ⟨fun i => (h.harmonic i.1).diff _,expand_order h.van⟩

variable [Fintype ι]

def pairing (d : ℕ) (H : ι → germs p) : (ι → RingC) →ₗ[ℂ] ℂ where
  toFun W := ∑ i, form d (H i) (W i)
  map_add' U V := by simp [Finset.sum_add_distrib]
  map_smul' r U := by simp [Finset.mul_sum]

lemma pairing_apply (d : ℕ) (H : ι → germs p) (W : ι → RingC) :
    pairing d H W = ∑ i, form d (H i) (W i) := rfl

lemma reduce (hh : Layer n H) (hb : ∀ i, (P * R i).natDegree ≤ 2*n) :
    pairing (n+1) H (P • lowerRow R) = pairing n (expand H) (P • R) := by
  simp only [pairing_apply,Pi.smul_apply,smul_eq_mul,lowerRow,Finset.mul_sum,map_sum,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,symbol (hh.harmonic i) _ (hb (i,j))]
  rfl

lemma base (hh : Layer n H) (ht : terms A H ∈ vanish p (n+1)) (P : RingC) :
    pairing (n+1) H (P • bump 0 A) = 0 := by
  have hz := form_zero ht P
  rw [terms,form_sum] at hz
  rw [pairing_apply,← hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,bump,mul_comm,form_C,form_mul _ _ (fun k hk =>
    restrict (hh.van i) (by omega))]

lemma annihilate (k : ℕ) (hh : Layer (n+k) H) (ht : tower k A H ∈ vanish p (n+1))
    (hp : P.natDegree ≤ 2*(n+1)) :
    pairing (n+k+1) H (P • bump k A) = 0 := by
  induction k generalizing ι with
  | zero => exact base hh ht P
  | succ k ih =>
    have hb (i) : (P * bump k (expand A) i).natDegree ≤ 2*(n+(k+1)) :=
      (deg_mul hp (bump_degree (expand A) k i)).trans (by omega)
    exact (reduce hh hb).trans (ih (more hh) ht)

end Heat.Helmholtz.Conic
