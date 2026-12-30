module

public import Heat.Helmholtz.JetGain

@[expose] public section

/-! Convert leading spatial equations directly into products annihilated by the null-conic moment functional. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}


variable {d : ℕ} {ι : Type*} {U A : ι → germs p} {q : ι → RingC}
  {L : RingC →ₗ[ℂ] ℂ}

def extend (q : ι → RingC) (i : ι × Fin 3) := coord i.2 * q i.1

def restrictSymbol [Fintype ι] (q : ι → RingC) (A : ι → germs p) :=
  ∑ i, C (ev (A i)) * q i

structure Block (L : RingC →ₗ[ℂ] ℂ) (n : ℕ) (U : ι → germs p) (q : ι → RingC) : Prop where
  sound : ∀ i, Sound n (U i)
  reads : ∀ i (P : RingC), P.natDegree ≤ 2*n → form n (U i) P = L (P * q i)

lemma base (h : Sound (n+1) u) : Block (form (n+1) u) n (Line.grad u) coord :=
  ⟨fun i => h.next (axis i),fun i _ hp => (symbol (h n (by omega)).2 i hp).symm⟩

lemma Block.next (h : Block L (n+1) U q) : Block L n (expand U) (extend q) := by
  refine ⟨fun i => (h.sound i.1).next (axis i.2),?_⟩
  rintro ⟨i,j⟩ P hp
  have ht := (h.sound i n (by omega)).2
  rw [Line.expand,←symbol ht j hp,h.reads _ _ ((deg_mul hp (coord_degree j)).trans (by omega))]
  simp only [extend,mul_assoc]

lemma Block.kill [Fintype ι] (h : Block L n U q) (ha : terms A U ∈ vanish p n)
    (P : RingC) (hp : P.natDegree ≤ 2*n) :
    L (P * restrictSymbol q A) = 0 := by
  rw [restrictSymbol,Finset.mul_sum,map_sum]
  rw [← form_zero ha P,terms,form_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [form_mul n _ (fun j hj => (h.sound i _ hj).1),h.reads i P hp,
    mul_left_comm,←smul_eq_C_mul,map_smul,smul_eq_mul]

lemma extend_degree (h : Bounded m q) : Bounded (m+2) (extend q) :=
  fun i => (deg_mul (coord_degree i.2) (h i.1)).trans (by omega)

lemma symbol_degree [Fintype ι] (h : Bounded m q) (A : ι → germs p) :
    (restrictSymbol q A).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact h i)

end Heat.Helmholtz.ScalarJet
